#!/bin/sh
# usage: check.sh [--write] [NAME]...
# Runs scripts through values.py, and compares what they print with out/. NAME is a script (rom) or its formulas (rom-values).
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE # the checks are assertions
write=
if [ "${1:-}" = --write ]; then write=1; shift; fi
if [ $# = 0 ]; then
    set -- quantities rom qrom specification multi_user lean_rows ideal_cipher generic_attacks
    for name in parameters paper rom qrom specification multi_user lean_rows ideal_cipher; do set -- "$@" $name-values; done
fi
said=$(mktemp)
trap 'rm "$said"' EXIT
for name; do
    case $name in
    *-values) python3 -B values.py "${name%-values}" > "$said" ;;
    *) python3 -B values.py "$name" main > "$said" ;;
    esac || { cat "$said"; exit 1; }
    if [ $write ]; then cp "$said" "out/$name.txt"; else diff -u "out/$name.txt" "$said"; fi
    echo "passed: $name"
done
