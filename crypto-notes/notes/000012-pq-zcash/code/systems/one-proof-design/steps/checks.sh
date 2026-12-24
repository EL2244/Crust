#!/bin/bash
# checks.sh DIR : the tests and mechanical checks, on the folder that ../run.sh has filled; each writes its .out here.
set -e; W=$(realpath "${1:?usage: checks.sh DIR}"); cd "$(dirname "$0")"; H=$PWD; ulimit -s 65536
python3 gates.py > gates.out &
python3 slots.py "$W/prog" > slots.out
for p in census pads refusals; do python3 $p.py "$W" > $p.out; done
(cd "$W"; "$H/bin/setup" circuit $(cut -d' ' -f2 shape) prog prog.cov) > setup.out
OMP_NUM_THREADS=4 python3 layout.py "$W" "$W/all.rec" > layout.out
OMP_NUM_THREADS=2 python3 history_test.py "$W" > history_test.out &
python3 test.py "$W" > test.out; for p in $(jobs -p); do wait $p; done
