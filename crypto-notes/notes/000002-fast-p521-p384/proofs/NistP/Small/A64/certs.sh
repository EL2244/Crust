#!/bin/bash
# certs.sh NAME..: finds the certificates of arith_cert in A64/NAME.lean (run in proofs/)
[ -d $(dirname $0)/../../../.lake/packages ] || { echo "no .lake/packages: not a Lake directory with its packages" >&2; exit 1; }
d=NistP/Small/A64; mkdir -p $d/certs; rc=0
for n in "$@"; do t=$d/.find$$.lean; { echo "import NistP.Arith.Hint.Field"; cat $d/$n.lean; } > $t
  ONLY=Small/ python3 tools-machine/fresh.py; lake build $(grep '^import' $t | cut -d' ' -f2) | grep -E '^(error|✖)'
  ARITH_CERT_DIR=$d/certs lake env lean $t || rc=1; rm $t; done; exit $rc
