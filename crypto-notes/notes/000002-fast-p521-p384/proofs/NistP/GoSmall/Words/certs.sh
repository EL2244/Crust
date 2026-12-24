#!/bin/bash
# certs.sh: finds the certificates of ModulusCerts.lean (in the Lake directory, after gen.py)
d=NistP/GoSmall/Words; t=$d/.find$$.lean; mkdir -p $d/certs
{ echo "import NistP.Arith.Hint.Field"; cat $d/ModulusCerts.lean; } > $t
ONLY=GoSmall/Words/Modulus python3 tools-machine/fresh.py; lake build $(grep '^import' $t | cut -d' ' -f2) | grep -A8 -E '^(error|✖)'
ARITH_CERT_DIR=$d/certs lake lean $t 2>&1 | grep -v '^[⚠✔w]'; rm $t
