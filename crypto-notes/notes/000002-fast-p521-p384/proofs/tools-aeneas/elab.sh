#!/bin/bash
# elab.sh [SED]: Funs under Lean's own do, against the one that the proofs are about (in a tree with .lake). SED injects a fault in the former.
set -e; cd "$(dirname "$0")/.."; t=$(mktemp -d); trap 'rm -rf $t' EXIT; mkdir $t/Fastp; export LEAN_PATH=$t:${LEAN_PATH:-$(lake env printenv LEAN_PATH)}
sed -E 's/\(toStr /(fastp.toStr /g; s/maxHeartbeats 1000000/maxHeartbeats 0/; s/^namespace fastp/set_option Aeneas.customDoElab false\nnamespace fastq\nopen fastp/; s/^end fastp/end fastq/; /^@\[rust_(fun|loop)/d; s/^@\[reducible, rust_trait_impl.*/@[reducible]/' Fastp/Funs.lean |
  perl -0pe 's/^( +)let (\w+) (\S+\n\1  if .*\n(?:\1  .*\n)*?\1  else ok (?:false|true)\n)/$1let $2 : Bool $3/gm' | sed "${1:-}" > $t/Fastp/Funs2.lean      # Lean's do needs the type of a comparison
cp Fastp/*.lean lean-toolchain tools-aeneas/Elab.lean $t/; mv $t/{Types,Steps,FunsExternal,Funs}.lean $t/Fastp; cd $t
for m in Types Steps FunsExternal Funs Funs2; do lean -o Fastp/$m.olean Fastp/$m.lean; done; lean Elab.lean
