#!/bin/bash
# linked.sh: links the library into a program and into a shared object for each architecture, and looks there for the machine code of the claims (Linked.lean).
# As controls, faults are planted in the code, the addresses, the data and the symbols of each file.
set -e; cd "$(dirname "$0")/.."; t=$(mktemp -d); trap 'rm -r "$t"' EXIT
lake build Gen.Asm.Objects Proof.Bytes.Decide > /dev/null; echo 'int main(void) { return 0; }' > $t/main.c
for a in x86_64 aarch64; do c=$a-linux-gnu
  make -s -C ../code CC=$c-gcc AR=$c-ar OUT=$t/$a $t/$a/libfastpq.a
  for kind in -pie -static -shared; do
    $c-gcc $kind -fPIC -o $t/linked $t/main.c -Wl,--whole-archive $t/$a/libfastpq.a -Wl,--no-whole-archive
    r=$(lake env lean --run tests/Linked.lean $c-nm $t/linked) || { echo "$r"; exit 1; }; echo "COUNT $a $kind: $r"
  done
  for fault in code hole data symbol; do
    r=$(lake env lean --run tests/Linked.lean $c-nm $t/linked $fault) || true; r=${r##*$'\n'}; echo "COUNT control, $fault: $r"; grep -qE '^([1-9][0-9]*) files, \1 differ' <<< "$r"
  done
done
