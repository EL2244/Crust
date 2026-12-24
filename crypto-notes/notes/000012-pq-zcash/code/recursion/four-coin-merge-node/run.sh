#!/bin/sh
# Writes the saved outputs. Run build.sh first. The times name the processor.
set -e
cd "$(dirname "$0")"
python3 layout.py > layout.out
python3 tools.py > tools.out
python3 chained.py > chained.out
bin/tests > tests.out
bin/tests-symbols > tests_symbols.out
for a in attacks attacks-input attacks-cut attacks-modulus; do bin/$a; done > attacks.out
{ grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | sed 's/^ /Processor: /'; bin/times; bin/times-symbols; } > merge_times.out
