#!/bin/sh
# Writes NAME.out for each script.
set -e
cd "$(dirname "$0")"
for name in bounds record_cost levels hiding_and_lean signer_and_lines; do
    python3 $name.py > $name.out
done
