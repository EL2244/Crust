#!/bin/sh
# PROCS sets the number of processes. With 4, about 10 minutes.
cd "$(dirname "$0")"; python3 kernels.py; python3 run.py 300 > run.out
