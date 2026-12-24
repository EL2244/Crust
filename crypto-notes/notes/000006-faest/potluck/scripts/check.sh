#!/bin/sh
# usage: check.sh [--write] [NAME]...
# Runs the scripts that compute figures, and compares what each prints with out/.
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE # the checks are assertions
write=
if [ "${1:-}" = --write ]; then write=1; shift; fi
[ $# -gt 0 ] || set -- values classical_bounds quantum_bounds comparison
said=$(mktemp)
trap 'rm "$said"' EXIT
for name; do
    python3 -B "$name.py" > "$said"
    if [ $write ]; then cp "$said" "out/$name.txt"; else diff -u "out/$name.txt" "$said"; fi
    echo "passed: $name"
done
