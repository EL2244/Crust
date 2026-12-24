#!/bin/sh
# Writes the generated files of this directory from the C and Rust implementations (go, symx64 and stagex on PATH).
set -e
cd "$(dirname "$0")"
code=$(realpath "${CODE:-../../../../../code/small}") t=$(mktemp -d)
(cd "$code" && LINES384="$t/lines.json" ARCH=aarch64 go run ./gen "$t")
python3 -c 'import json, sys; json.dump([r for r in json.load(open(sys.argv[1])) if "_" not in r["Piece"]], open("lines.json", "w"), indent=1)' "$t/lines.json"
rm -r "$t" && rm -rf words *Data.lean *Plan.lean *x[0-9].lean
python3 gen.py "$code"
