#!/bin/sh
# Writes the saved outputs, and fails if a test does. params.py also writes shapes.inc, which the second build compiles in.
set -e
cd "$(dirname "$0")"
sh build.sh
bin/ledger counts > counts.out
python3 params.py > params.out
sh build.sh
for mode in test hiding sizes; do bin/ledger $mode > $mode.out; done
{ grep -m1 'model name' /proc/cpuinfo; bin/ledger times; } > ledger_times.out
python3 epochs.py > epochs.out
python3 figures.py > figures.out
