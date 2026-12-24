#!/bin/bash
# dump.sh OUT JOBS KIND:N:FILE ...: writes and builds the modules Disk* in the new folder OUT. They hold each FILE as od prints it, one numeral a line with
# a digit 1 in front. KIND is trw for a list, printed in bytes, or place for a placement, printed in 64-bit little-endian words. The module Disk
# names the files by kind and number, as Aggregate.Kernel.Dump reads them.
set -euo pipefail
out=$1 jobs=$2; shift 2; imports= trw= place=
mkdir "$out"
for x; do
  IFS=: read -r kind n file <<< "$x"; size=$(stat -c %s "$file")
  case $kind in trw) unit=x1;; place) unit=x8; [ $((size % 8)) = 0 ];; *) exit 2;; esac
  { echo "noncomputable def Disk.$kind$n : List Nat := ["
    od -An -v -t $unit --endian=little -w2048 "$file" | sed 's/ //g; s/^/0x1/; s/$/,/'
    echo "]"; } > "$out/Disk$kind$n.lean"
  imports+="import Disk$kind$n"$'\n'
  printf -v $kind '%sif n = %s then Disk.%s else ' "${!kind}" $n $kind$n
done
printf 'import Aggregate.Kernel.Statement.Dump\n%snoncomputable def Disk.dump : Aggregate.Kernel.Dump :=\n  ⟨fun n => %s[],\n   fun n => %s[]⟩\n' \
  "$imports" "$trw" "$place" > "$out/Disk.lean"
cd "$out"; export LEAN_PATH=$out:$LEAN_PATH
ls Disk?*.lean | sed 's/.lean$//' | xargs -P "$jobs" -I{} lean -j1 -o {}.olean {}.lean
lean -D linter.unusedVariables=false -o Disk.olean Disk.lean
