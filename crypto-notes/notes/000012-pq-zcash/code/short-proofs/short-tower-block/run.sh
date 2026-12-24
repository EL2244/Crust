#!/bin/bash
# run.sh : tests on the toy program, which needs no wallet proof -> run.out
# run.sh FILES BLOCKS : the same tests on real batches (see costs.sh) -> real.out
# The toy has the size of the real program, so it runs the real formats. FORMATS lists the g to test.
# LEAN names the program verify of systems/proof-tower-machine-checks; it needs a whole circuit file.
H=$(realpath "$(dirname "$0")"); B=$H/bin; L=$H/../folded-tower-openings/levels.tsv; mkdir -p $H/work; ulimit -s 65536
[ -x $B/block-proof ] || { echo "run build.sh first" >&2; exit 1; }
if [ -n "$1" ]; then
  F=$(realpath $1); K=$(realpath $2); cd "$H/work" || exit; mkdir -p live; cp $F/top.prog $F/top.fmt live || exit 1; C=$F/image
  client() { (cd "$F" || exit; DEL=$1 $B/compile-client-hooks batch.kf tag.bin $H/work/$2/top.prog 13 29 20 > /dev/null); }
else
  cd "$H/work" || exit; mkdir -p live toy; K=$H/work/toy; C=live; head -c 64 /dev/zero > tag
  client() { DEL=$1 $B/compile-client-hooks toy:14,29,11 tag $2/top.prog > /dev/null; }
  $B/compile-client toy:14,29,11 tag live/top.prog | head -1 | cut -d: -f2-
  python3 $H/make_formats.py $L live/top.prog live/top.fmt
  $B/block-proof toy live tag toy 6144 5000; mv toy/statement toy/statement.6144
fi
mkdir -p position untied; cp live/top.prog position; python3 $H/make_formats.py $L live/top.prog position/top.fmt position
client 40 untied; cp live/top.fmt untied
batches() { for ((i = 0; i < ($1 + 1023) / 1024; i++)); do echo $K/batch.$((i % 6)); done; }
statement() { python3 $H/statements.py $K/statement.6144 s$1 first:$1; }
payments=(300 1200 2500 5000 10000 20000 40000)
for g in ${FORMATS:-0 1 2 3 4 5 6}; do
  n=${payments[g]}; statement $n; A="$C s$n samples$g $(batches $n)"; mkdir -p samples$g
  echo "== format $g, $n payments"
  BITS=1 $B/block-proof prove $C s$n p $(batches $n) | grep level
  $B/tests trace $A; $B/tests stops $A; $B/tests masks $A
  case $g in 0|1|3) $B/tests cheats $A; OTHER=$C $B/tests other untied s$n samples$g $(batches $n);; esac
done
[ -z "$1" ] || { mkdir -p long; $B/tests long $C s300 long $(batches 300); }
echo "== list by position"
for n in 700 3000; do statement $n; mkdir -p by-position$n; A="position s$n by-position$n $(batches $n)"; $B/tests masks $A; $B/tests cheats $A; done
echo "== loader"
statement 300; FRESH=1 RUNS=1 $B/block-proof prove $C s300 p $(batches 300) > /dev/null
pin=$($B/block-proof digest $C)
python3 $H/bad_files.py live bad | while read name; do
  echo "$name: $($B/block-proof verify bad/$name s300 p | cut -d, -f1); pinned: $(PIN=$pin $B/block-proof verify bad/$name s300 p)"; done
echo "two-queries under its own digest:"; $B/forge bad/two-queries s300 forged $(batches 300)
if [ -n "$LEAN" ]; then echo "== Lean's verifier on the samples"
  for d in samples0 samples1 samples3 long; do $LEAN $C < $d/queue 2> /dev/null > $d/lean & done; wait
  for d in samples0 samples1 samples3 long; do echo "$d: $(wc -l < $d/lean) verdicts, $(grep -c true $d/lean) true, $(diff $d/lean $d/verdicts | grep -c '^<') differ"; done; fi
echo "== one thread, same draws"
OMP_NUM_THREADS=1 FRESH=1 $B/block-proof prove $C s300 p1 $(batches 300) > /dev/null; cmp p p1 && echo same proof
echo "== resident verifier"
printf 's300 p\ns300 p\ns1200 p\n' | $B/block-proof serve $C | cut -d, -f1
echo "portable: $($B/verify-portable verify $C s300 p | cut -d, -f1)"
