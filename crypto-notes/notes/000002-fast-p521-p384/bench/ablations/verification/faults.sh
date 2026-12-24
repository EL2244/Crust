#!/bin/sh
# faults.sh: plants wrong changes in copies of chain.h and of the squarings, and fails unless the tests notice each. Minutes.
set -eu
cd "$(dirname "$0")"
small=../../../code/small copy=$(mktemp -d); trap 'rm -rf "$copy"' EXIT
while IFS='|' read -r file change; do
  case "$change" in *PAIR*) grep -q -w avx512ifma /proc/cpuinfo || { echo "skipped, needs IFMA: $change"; continue; };; esac
  if [ $file = chain.h ]; then p=chains cc=gcc skip=curve; else p=roots cc=clang skip=none; fi
  cp $p.c chain.h squarings*.h $copy; sed -i "$change" $copy/$file; sed -i "s|\"\.\./\.\./\.\./code/small/tests|\"../tests|" $copy/$p.c
  [ -z "$change" ] || ! cmp -s $file $copy/$file || { echo "no change: $change"; exit 1; }
  $cc -O2 -std=gnu99 -w -I. -I$small/c -o $copy/$p $copy/$p.c $(ls $small/c/*.c | grep -v /$skip.c) $small/asm/machine_$(uname -m).S
  [ -n "$change" ] || { ONLY=detected $copy/$p test > $copy/out; continue; } # an unchanged copy has to pass
  ! ONLY=detected $copy/$p test > $copy/out || { echo "not noticed: $change"; exit 1; }
  echo "$(tail -n 1 $copy/out)"
done <<'END'
squarings384.h|
chain.h|
squarings384.h|s/, 0)) add_delta(t + 3, 1);/, 0)) {}/
squarings384.h|s/branching_fold(t), 0)) add_delta(t, 1);/branching_fold(t), 0)) {}/
squarings384.h|s/add_delta(t, fold(t, fold(t + 3, 0, 0), 0));/fold(t, fold(t + 3, 0, 0), 0);/
squarings384.h|s/add_delta(t, fold(t, fold(t + 3, 0, 0), 0));/fold(t + 3, 0, 0), add_delta(t, fold(t, 0, 0));/
squarings384.h|s/m >> 32, c, 0/m >> 31, c, 0/
squarings384.h|s/, f3 += c;/;/
squarings384.h|s/f3 = e3 - c;/f3 = e3;/
squarings521.h|s/s\[10\] >> 48 << 7/s[10] >> 48 << 6/
squarings521.h|s/(s\[k\] & 0xffffffffffff) + (k ? s\[k - 1\] >> 48/(s[k] \& 0xffffffffffff) + (k ? s[k - 1] >> 48 \& 0x1fff/
squarings521.h|s/PAIR(53, 52)/PAIR(52, 52)/
chain.h|s/both_zero(f, AT(S1), AT(S2)), fastp_get(f, T1, AT(S1))/fastp_get(f, T1, AT(S2))/
chain.h|s/both_zero(f, AT(S1), AT(S2)), fastp_get(f, T1, AT(S1))/fastp_get(f, T1, AT(S1))/
chain.h|s/length_of(size) >= 5 \* fives(c) || //
chain.h|s/length_of(k\[0\]) > (how.points + 1) \* columns_once(c) || //
chain.h|s/ || !(odd(size) | odd(k\[0\])))/)/
chain.h|s/return n > 0 && of_g <= MOST_G;/return n > 0;/
chain.h|s/ || n <= how.to_zero)/)/
END
