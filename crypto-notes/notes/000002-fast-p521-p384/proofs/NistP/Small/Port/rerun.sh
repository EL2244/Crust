#!/bin/bash
# rerun.sh: lowers the crate without overflow checks, writes the faults, and regenerates what follows.  rerun.sh lower: only the IR
set -e; unset STRIP CHECKS PANIC NOINLINE MORE TC; [ -z "$AS" ] || export $AS; cd "$(dirname "$0")"; c=../../../../code/small; x=proofs/NistP/Small/Port; only=$1; export CHECKS=
for t in "asm x86_64 x86" "asm aarch64 a64" "plain x86_64 plain"; do set -- $t; PORTABLE=$1 python3 ../Rust/lower.py $c $2-unknown-linux-gnu $3.ll; done
[ "$only" != lower ] || exit 0
python3 faults.py $c
J=${J:-4} T=3600 ${GO:-../local.sh} -s code/small -s $x -s proofs/NistP/Small/Check -s proofs/tools -g $x -r 'lake build smallp stagex > /dev/null; python3 NistP/Small/Port/gen.py | grep -v ": PROVED"; test ${PIPESTATUS[0]} = 0 && rm -f NistP/Small/Port/f*/{chains,jobs,specs}'
