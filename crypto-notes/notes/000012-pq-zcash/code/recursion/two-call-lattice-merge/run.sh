#!/bin/sh
# builds, runs everything and rewrites the saved outputs
set -e
cd "$(dirname "$0")"
python3 gaussian_table.py > gaussian_table.out
python3 pasta_basis.py > pasta_basis.out
python3 parameters.py > parameters.out
python3 -B sizes.py > sizes.out
sh build.sh
bin/tests > tests.out
python3 reference.py > reference.out
{ bin/forgery; bin/forgery-float; } > forgery.out
echo "One core of:$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2)" > costs_times.out
bin/costs > costs.out 2>> costs_times.out
