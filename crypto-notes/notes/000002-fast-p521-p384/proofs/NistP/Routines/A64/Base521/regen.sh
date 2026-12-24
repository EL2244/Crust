#!/bin/sh
# Writes the text, the stages, the certificates and the Lean files from the code (symx64, stagex and lanex on PATH); tools-kernel/intree.py splits them.
cd "$(dirname "$0")" && rm -f *Data.lean *Plan.lean *x[0-9].lean && exec python3 gen.py "${CODE:-../../../../../code/small}"
