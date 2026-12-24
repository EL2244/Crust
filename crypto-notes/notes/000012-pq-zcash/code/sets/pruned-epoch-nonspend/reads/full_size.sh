#!/bin/bash
# full_size.sh : after build.sh, reads 14 entries of a full-size epoch tree in each mode, on one core. It needs about 16 GB of memory.
set -e; cd "$(dirname "$0")/.."; export OMP_NUM_THREADS=1
echo "processor: $(lscpu | sed -n 's/^Model name: *//p'), one core"
bin/reads_test c 1.2288e8 14; bin/reads_test d 1.2288e8 14
