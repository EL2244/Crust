#!/bin/sh
# PROCS sets the number of processes. With 4, the three take about 5, 2 and 15 minutes.
set -e; cd "$(dirname "$0")"; python3 kernels.py
python3 measure.py 500 > measure.out
python3 whole.py 500 > whole.out
python3 fault_runs.py 1 > fault_runs.out
