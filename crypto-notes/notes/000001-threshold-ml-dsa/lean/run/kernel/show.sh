#!/bin/bash
# show.sh WORK SHOW KIND:N:FILE ...: builds and replays SHOW.lean on the modules in WORK, and tests the axioms of its theorem. Controls follow.
# A module in the place of KPassed that gives the name of the claim another meaning must be refused. Each FILE is dumped again, unchanged and with
# a bit of its last byte changed, and the module that compares the data with the end of the dump must pass on the first and fail on the second.
# If RELEASE names an unpacked Lean 4.35.0, con-leche and nanoda check the theorem too, with all that it rests on (kernels of tools/lean), in slices:
# each written module is a slice of its own.
set -uo pipefail
work=$1 show=$2; shift 2; k=$(cd "$(dirname "$0")" && pwd); d=$work/again
(cd "$k" && lean -o "$work/disk/$show.olean" $show.lean) | tee "$work/log" || exit 1
[ "$(cat "$work/log")" = "'shown' depends on axioms: [propext, Classical.choice, Quot.sound]" ] || exit 1
replay=$k/../../../../../tools/lean/Replay.lean
echo load $(cd "$work/disk" && ls *.olean | grep ^Disk | sed 's/.olean$//') | lean --run "$replay" || exit 1
echo load $show | lean --run "$replay" && echo "replayed $show" || exit 1
if [ -n "${RELEASE:-}" ]; then
  x=$work/claims; mkdir "$x" && printf 'part shown %s %s %s %s %s\nclaim %s shown\nheavy K* W*\n' "$work/disk" "$k" "$work/disk" "$work/gen" "$k/../.." $show > "$x/claims.txt" && : > "$x/basis.txt" &&
    (ulimit -s unlimited && HEAVY=999 THREADS=1 LEAN435=$RELEASE python3 -B "${replay%/*}/check.py" -C "$x" kernels --slices --split-numerals) || exit 1
fi
verdict() { # verdict WHAT WANTED WORDS FILE: Lean accepts the file, or refuses it with these words
  local got=unclear
  if LEAN_PATH=$d:$LEAN_PATH lean "$4" > "$work/log" 2>&1; then got=accepted; elif grep -q "$3" "$work/log"; then got=refused; fi
  echo "$1: $got"; [ $got = $2 ] || exit 1
}
claim=$(sed -n 's/^theorem shown : _root_[.]\([A-Za-z.]*\) .*/\1/p' "$k/$show.lean") && mkdir "$d" || exit 1
printf 'import Disk\ndef %s (_ : Aggregate.Kernel.Dump) : Prop := True\ntheorem Aggregate.Iop.Fidelity.Kernel.dumped : %s Disk.dump := trivial\n' $claim $claim > "$d/KPassed.lean"
(cd "$d" && lean -o KPassed.olean KPassed.lean) || exit 1
verdict "another meaning of the claim" refused 'already contains' "$k/$show.lean"
for x; do
  IFS=: read -r kind n file <<< "$x"
  case $kind in trw) test=KF${n}L.lean;; *) test=$(cd "$work/gen" && ls KF${n}P[0-9]*.lean | sort -V | tail -n 1);; esac
  for bit in 0 1; do
    python3 -c 'import sys; b = bytearray(open(sys.argv[1], "rb").read()); b[-1] ^= int(sys.argv[2]); sys.stdout.buffer.write(b)' "$file" $bit > "$work/file" &&
      rm -rf "$d" && bash "$k/dump.sh" "$d" 1 "$kind:$n:$work/file" || exit 1
    verdict "$(basename "$file") with $bit bits changed" $([ $bit = 0 ] && echo accepted || echo refused) decide "$work/gen/$test"
  done
done
