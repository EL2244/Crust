#!/bin/sh
# sh warden.sh test > warden_test.out; sh warden.sh times > warden_times.out (one core)
cd "$(dirname "$0")" || exit 1
gcc -O3 -march=native -fno-strict-aliasing warden.c -o warden || exit 1
if [ "$1" = test ]; then ./warden test || exit 1; else
  grep -m1 'model name' /proc/cpuinfo
  # messages, nu, log n, j, t, compressions, sessions
  for a in "8 14 11 0 79 1 99" "7 17 13 3 108 12 51" "7 21 17 5 74 201 15" "7 24 20 7 70 849 5" "7 25 21 7 68 3221 5"; do ./warden run $a || exit 1; done
fi
rm warden
