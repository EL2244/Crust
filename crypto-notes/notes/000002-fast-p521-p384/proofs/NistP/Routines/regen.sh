#!/bin/bash
# Writes the texts, stage files, certificates and modules on the routines anew, after Small/X86/text.py.  Every family has a script regen.sh, or a file routines.txt: label, file for the text, generator.
set -e; unset LEAN_STACK_SIZE_KB; cd "$(dirname "$0")"; code=${CODE:-../../../code/small}; t=$(mktemp -d); cp -r $code/asm $t/
(cd "$code"; STAGES=$t/pieces.json ARCH=x86_64 go run ./gen $t/asm; cmp $t/asm/machine_x86_64.S asm/machine_x86_64.S)
export STAGED=$t/pieces.json MACHINE=$PWD/../Small/X86/machine.S
family() {
  [ -e $1/routines.txt ] || { [ ! -e $1/regen.sh ] || (cd "$1"; bash regen.sh); return; }
  while read label file gen; do
    python3 cut.py $MACHINE $label $1/$file && python3 $1/$gen $STAGED --certificates || return 1
  done < $1/routines.txt
}
for d in ${@:-*/ */*/}; do family $d & jobs+=($!); done; for j in ${jobs[@]}; do wait $j; done
