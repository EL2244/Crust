#!/bin/sh
# Writes the modules that follow from the code.
set -e; cd "$(dirname "$0")/.."
first='programs keccak pools kem_modules kem_backed kem_top kem_proved dsa_modules'
for g in $first $(ls tools/*.py | sed 's,tools/,,; s,.py$,,' | grep -vE "faults|expand|bounds|room|under|^($(echo $first | tr ' ' '|'))$"); do python3 tools/$g.py > /dev/null; done
