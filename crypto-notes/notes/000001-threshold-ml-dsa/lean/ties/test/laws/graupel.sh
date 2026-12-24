#!/bin/bash
# graupel.sh: evaluates the models on the inputs of Graupel.lean and GraupelKeygen.lean, and compares the values with
# those that tests/laws.rs of graupel and graupel-keygen read. It needs the built ties and six minutes. With the word write it writes
# the files anew.
set -euo pipefail
cd "$(dirname "$0")/../.."
for pair in Graupel:core GraupelKeygen:keygen; do
  file=../../code/graupel/${pair#*:}/laws/values.txt
  out=$(${RUN_LEAN:-lake env lean} --run "test/laws/${pair%:*}.lean") || { echo "$out"; exit 1; }
  if [ "${1:-}" = write ]; then echo "$out" > "$file"; else diff -q - "$file" <<< "$out"; fi
done
echo pass
