#!/bin/bash
# ifma_faults.sh (in the Lean package, after a build; wordx on the path): changes end and d of division.go in a copy of the package, one fault at a time.  IfmaMain has to fail for each.
W=NistP/GoSmall/Words; t=$(mktemp -d) || exit 1; bad=0; kept="IfmaTree.lean IfmaCode.lean ifma.json ifma.units.fn"; (cd "$W" || exit 1; cp $kept $t); grep -v '^#' $W/ifma.units | awk '{print $2}' > $t/u
try() { rm -rf "$t/p"; cp -r ../go $t/p; sed -i "$1" $t/p/division.go; [ $2 = passes ] || ! cmp -s ../go/division.go $t/p/division.go || bad=1
  (cd "$W" || exit 1; for x in lean:IfmaTree.lean json:ifma.json; do UNITS=1 go run dump/main.go $t/p amd64 ${x%:*} go.txt $t/u $(ls *.go | grep -v vectors_) units/amd64.go | sed 's/Words[.]Amd64/Words.Ifma/' > ${x#*:}; done)
  [ $2 = passes ] || { [ -s $W/ifma.json ] && ! cmp -s $W/ifma.json $t/ifma.json; } || { echo "not read: $1"; bad=1; }
  python3 $W/gen.py ifma > /dev/null; lake build NistP.GoSmall.Words.IfmaMain > /dev/null && r=passes || r=refused; echo "$r: $1"; [ $r = $2 ] || bad=1; (cd "$t" || exit 1; cp $kept $OLDPWD/$W); }
try 's/room\[25:\]/room[8:]/' refused
try 's/return \*less/return *z/' refused
try 's/less.sub(z, &md.m)/less.sub(z, z)/' refused
try 's/\[laneD\] >> 5/[laneF] >> 5/' refused
try '' passes
rm -rf "$t"; exit $bad
