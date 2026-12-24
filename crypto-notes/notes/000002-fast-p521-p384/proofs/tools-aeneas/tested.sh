#!/bin/bash
# tested.sh DIR [rust|lean]: runs the checks of the translation and writes tested.txt from their output; DIR holds the files of cosim.sh.
# The two halves can run apart, as those of cosim.sh: rust (cargo, Charon, Aeneas), then lean (after a build).
# The layouts and the choice of field are run for the architecture of the host: DIR/other takes the cases of the other one (cosim.sh CODE DIR/other cases).
set -euo pipefail; d=$(mkdir -p $1 && cd $1 && pwd); part=${2:-both}; cd "$(dirname "$0")/.."; t=tools-aeneas; c=../code/small
if [ $part != lean ]; then bash $t/cosim.sh $c $d rust > /dev/null; {
  echo '== translate.sh --check'; bash $t/translate.sh $c --check | grep -v '^[0-9a-f]\{64\} '
  echo '== controls.sh rust'; bash $t/controls.sh $c rust
} > $d/rust.txt; fi
[ $part = rust ] && exit
export LEAN_PATH=$(lake env printenv LEAN_PATH)
export OBJECTS=${OBJECTS:-$d/objects}; other=$([ ! -d $d/other ] || { cp -r $d/Fastp $d/other; echo $d/other; })
{ for x in $d $other; do echo "== cosim.sh, ASSEMBLY = $(cat $x/lines.offered)"; bash $t/cosim.sh - $x lean; done
  echo '== elab.sh'; bash $t/elab.sh | grep -o '[0-9]* definitions, .*'
  echo '== controls.sh lean'; bash $t/controls.sh $d lean
} > $d/lean.txt
{ echo '# Written by tested.sh.'; cat $d/rust.txt $d/lean.txt; } > $t/tested.txt
