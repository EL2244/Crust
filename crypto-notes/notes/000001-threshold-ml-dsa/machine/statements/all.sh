#!/bin/bash
# all.sh WORK65 WORK87: writes the text files and counts.out of this folder from builds of quorum-65 and quorum-87
set -- "$(realpath "$1")" "$(realpath "$2")"; cd "$(dirname "$0")" || exit 2; set -e; exec > counts.out
on=Threshold.Moulin.SecureOn,Threshold.Processor.written,Machine.x64,Machine.a64; calls=Threshold.Processor.HoldsAll,Threshold.Processor.ShownIn
row() { echo "# $1"; python3 -B reach.py "${@:3}" > text; head -n 3 text; echo; case $2 in *-secure.txt|*-calls.txt) ! grep '^-- Small\.' text >&2;; esac || exit 1; if [ $2 = - ]; then rm text; else mv text "$2"; fi; }
row "forgery on binaries, ML-DSA-65" quorum-65-secure.txt $1 MoulinBinary.Stmt,Processor.Image $on
row "forgery on binaries, ML-DSA-87" quorum-87-secure.txt $2 MoulinBinary.Stmt,Processor.Image $on
row "the verifier of the games, ML-DSA-65" quorum-65-verify.txt $1 Fips.Verify Threshold.Fips.verify
row "forgery on the program, ML-DSA-65" - $1 Moulin.Check Threshold.Moulin.Secure
row "single calls, beyond the first" quorum-65-calls.txt $1 MoulinBinary.Check $calls $on
if grep -l '^-- Small\.' quorum-*-secure.txt quorum-65-calls.txt >&2; then exit 1; fi   # games and calls do not rest on the small machine
row "function, beyond these" - $1 MoulinBinary.Check Threshold.Moulin.JoinedOn,Threshold.Moulin.Refines,Threshold.Moulin.Wiped,Threshold.Moulin.Staged,Threshold.Moulin.fits $on,$calls
row "leakage transformers, beyond the first and single calls" - $1 MoulinBinary.Check Small.Data.held,Small.Data.wide,Small.Data.lift,Small.X64.full,Small.A64.view $on,$calls
row "the solvers, beyond the first" - $1 MoulinBinary.Check Threshold.Moulin.On.reduce,Threshold.Moulin.fits $on
row "the tests of the calling program, beyond the first" quorum-65-caller.txt $1 Caller.Check,MoulinBinary.Stmt Threshold.Caller.Decides,Threshold.Caller.Fronts,Threshold.Caller.Binds $on
