#!/bin/bash
# decode_times.sh : after build.sh, runs the extractor on full tables of both formats, on one core; writes decode_times.out
set -e; cd "$(dirname "$0")"; ulimit -s 65536; export OMP_NUM_THREADS=1 OMP_STACKSIZE=64M
{
  echo "processor:$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2); one core"
  ${PIN:-taskset -c 0} ../bin/extract-4096 4 10 "0,44,15,20;4,32,14,16;4,24,13,18" 4 x 0 1023 1023 1023 1023
  ${PIN:-taskset -c 0} ../bin/extract-16384 4 12 "0,56,16,19;4,36,16,16;4,25,16,17:8,8" 4 x 0 4095 4095 4095 4095
} > "${OUT:-decode_times.out}" 2>&1
