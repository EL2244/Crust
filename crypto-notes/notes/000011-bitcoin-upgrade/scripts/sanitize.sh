#!/usr/bin/env bash
# Builds verify.c, verify_time.c, hashsig.cpp or faest/test.c with the flags in $SANITIZE and runs its tests. Called by check.sh.
#   bash sanitize.sh vectors|validation|frontier|faest
set -euo pipefail
cd "$(dirname "$0")/$1"
x86() { [ "$(uname -m)" = x86_64 ]; }
case $1 in
  vectors)
    gcc -O2 $SANITIZE -DSLACK=0 -include checked.h verify.c -lcrypto -o verify
    ./verify < verify.csv && ./verify < verify_long.csv ;;
  validation)
    gcc -O2 $SANITIZE verify_time.c -lcrypto -lgmp -o verify_time
    ./verify_time ../schnorr/vectors.out ;;
  frontier)
    for lanes in "" "$(x86 && echo -mavx2 || echo -D__AVX2__)"; do
      g++ -O2 $SANITIZE $lanes hashsig.cpp -o hashsig
      for set in "45 5 16 35 0 10 81920 0" "63 7 16 35 0 14 57344 0" "41 5 32 24 386 11 81920 111" "12 3 16 32 240 40 1000 160" "57 8 4 68 0 10 1280 0"; do
        for mode in test vector count; do ./hashsig $mode $set > /dev/null; done
      done
    done ;;
  faest)
    python3 crt.py 11 7 17 8 13 10 19 3 17 12 16 1 16 16 8 16
    gcc -O2 $SANITIZE -DPORTABLE test.c -lcrypto -o test_portable
    ./test_portable 509 > /dev/null &
    gcc -O2 $SANITIZE -maes -mpclmul -mavx2 -mbmi -mbmi2 test.c -lcrypto -o test_optimized
    ./test_optimized 31 > /dev/null
    wait $! ;;
  *) exit 2 ;;
esac
