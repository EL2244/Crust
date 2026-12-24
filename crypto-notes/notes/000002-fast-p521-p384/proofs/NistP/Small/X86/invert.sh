#!/bin/bash
# invert.sh: cuts the parts of INVERT out of machine.S and finds their certificates (in the Lake directory, after lake build invx)
[ -d $(dirname $0)/../../../.lake/packages ] || { echo "no .lake/packages: not a Lake directory with its packages" >&2; exit 1; }
set -e; d=NistP/Small/X86; t=$d/.find$$.lean; mkdir -p $d/certs; rm -f $d/certs/Inv*
invx $d/machine.S NistP/Small/Dump/mulx521.txt $d/inv521.fn; invx $d/machine.S NistP/Small/Dump/mulx384.txt $d/inv384.fn
for c in InvertCerts Invert52Certs; do
{ echo "import NistP.Arith.Hint.Field"; cat $d/$c.lean; } > $t
ONLY=Small/X86/Invert python3 tools-machine/fresh.py; lake build $(grep '^import' $t | cut -d' ' -f2) > /dev/null
ARITH_CERT_DIR=$d/certs lake lean $t > $t.log 2>&1 || ! grep -q 'no certificate' $t.log || { cat $t.log; exit 1; }; rm $t*
done
