#!/bin/bash
# rerun.sh: lowers the crate and the C to LLVM's IR (rustc 1.89.0 with llvm-tools and the AArch64 target; clang 18), and regenerates what follows from it.
# rerun.sh lower: only the IR.  AS="PANIC=abort CHECKS=on": other builds, for tests (lower.py)
set -e; unset STRIP CHECKS PANIC NOINLINE MORE TC PORTABLE; [ -z "$AS" ] || export $AS; cd "$(dirname "$0")"; c=../../../../code/small; x=proofs/NistP/Small
python3 lower.py $c x86_64-unknown-linux-gnu x86.ll; python3 lower.py $c aarch64-unknown-linux-gnu a64.ll
python3 ../Clang/lower.py $c x86_64-linux-gnu ../Clang/x86.ll; python3 ../Clang/lower.py $c aarch64-linux-gnu ../Clang/a64.ll; bash ../Extra/lower.sh; bash ../Cpu/lower.sh $c
[ "$1" != lower ] || exit 0
./modes.sh $c; python3 refused.py $c; python3 faults.py $c; python3 returns.py $c; python3 tuned_faults.py $c; python3 ../Clang/gen.py; python3 ../Init/gen.py; python3 ../Cpu/gen.py
J=${J:-8} T=3600 ${GO:-../local.sh} -s code/small -s $x/Rust -s $x/Cpu -s $x/Check -s proofs/tools -g $x/Rust -g $x/Cpu -r 'set -e; unset STRIP CHECKS PANIC NOINLINE MORE TC PORTABLE; lake build smallr stagex > /dev/null; python3 NistP/Small/Rust/gen.py; python3 NistP/Small/Rust/tuned.py; bash NistP/Small/Cpu/heads.sh'
