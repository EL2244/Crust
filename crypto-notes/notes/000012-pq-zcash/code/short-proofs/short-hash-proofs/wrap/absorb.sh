#!/bin/bash
# absorb.sh: the time that the tower's batch prover takes for one payment, on one core, when a slot checks the
# two wallet proofs, their Wrap or their double Wrap. Run payments.sh and inputs.sh first.
# The 1,024 slots repeat eight payments.
cd "$(dirname "$0")"
B=$PWD/../../../shared/wallet-proof/batch/bin
shape() { grep "^$1 " shapes/wrap.txt | cut -d' ' -f2; }
export SEED=0
ulimit -s 65536
mkdir -p work/absorb
cp work/tower/files/{reg.txt,tag.bin} work/absorb
cp work/pair.prog work/absorb/base.prog; cp work/pair.rec work/absorb/base.rec
bin/wrap e work/pair.prog $(shape pair) 9 work/absorb/wrap.prog > /dev/null
bin/wrap e work/pair-inner5.prog $(shape pair-double) 9 work/absorb/double.prog > /dev/null
if [ ! -e work/absorb/double.rec ]; then
  for i in 0 1 2 3 4 5 6 7; do
    bin/wrap p work/pair.prog $(shape pair) work/pair.rec 0 $i work/absorb/a > /dev/null; cat work/absorb/a.rec >> work/absorb/wrap.rec
    bin/wrap p work/pair.prog $(shape pair-inner) work/pair.rec 0 $i work/absorb/a > /dev/null
    bin/wrap p work/pair-inner5.prog $(shape pair-double) work/absorb/a.rec 0 0 work/absorb/b > /dev/null; cat work/absorb/b.rec >> work/absorb/double.rec
  done
fi
cd work/absorb || exit
export OMP_NUM_THREADS=1
grep -m1 'model name' /proc/cpuinfo | cut -d: -f2
levels="(1,32,20,111)(4,3,17,11)(4,5,17,11)(4,7,16,11)"
for n in base wrap double; do
  read calls hints <<< $(od -An -tu4 -N8 $n.prog)
  echo "== $n: calls $calls, hints $hints"
  $B/format $n.prog 7 $(((calls + 63) / 64)) $(((calls + (hints + 11) / 12 + 64) / 64)) 4 "$levels" $n.kf 00 tag.bin | grep -v ^FD
  for i in $(seq 128); do cat $n.rec; done > full
  $B/prove $n.kf full out 3 2>&1
done
