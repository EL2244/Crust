#!/usr/bin/env bash
# Reruns programs in a temporary copy and compares each result with its saved .out file.
#   bash run.sh bounds/dspr weights    the programs named; ../check.sh has the lists
#   bash run.sh timings                the timings, which vary from run to run
# With SHRINCS_BIP set, the programs use the reference code of SHRINCS. FAEST_REF names a built checkout of FAEST's.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export FAST="-O3 -maes -mpclmul -mavx2 -mbmi -mbmi2 -mtune=skylake" MODE=${1:?}
if [ "$(uname -m)" != x86_64 ]; then
  FAST="-O3 -DPORTABLE"
  [ "$MODE" != timings ] || { echo "The timings need x86-64."; exit 1; }
fi
if [ -n "${SHRINCS_BIP:-}" ]; then SHRINCS_BIP=$(realpath -e "$SHRINCS_BIP"); else unset SHRINCS_BIP; fi
if [ -n "${FAEST_REF:-}" ]; then FAEST_REF=$(realpath -e "$FAEST_REF"); else unset FAEST_REF; fi
here=$(realpath "$(dirname "$0")")
NOTE_000006=$(realpath -m "$here/../../000006-faest")
export here NOTE_000006
copy=$(mktemp -d)
export FIGURES=$copy
cp -r "$(dirname "$0")/." "$copy"
cd "$copy"
echo "Results go to .new files under $copy"

produce() {
  case $1 in
    model_check) python3 model_check.py 2 && python3 model_check.py 3 && python3 model_check.py 4 ;;
    faults_own)  env -u SHRINCS_BIP python3 faults.py ;;
    verify)      gcc -O2 verify.c -lcrypto -o verify && ./verify < verify.csv && ./verify < verify_long.csv ;;
    keygen)      python3 ../machine.py "gcc $FAST keygen.c" && gcc $FAST keygen.c -lm -o keygen && ./keygen ;;
    taproot)     python3 ../machine.py "gcc -O2 taproot.c, libsecp256k1 $(pkg-config --modversion libsecp256k1)" &&
                 gcc -O2 taproot.c $(pkg-config --cflags --libs libsecp256k1) -o taproot && ./taproot ;;
    reference)   python3 reference.py "$FAEST_REF" ;;
    test)        python3 crt.py 11 7 17 8 13 10 19 3 17 12 16 1 16 16 8 16 > /dev/null && gcc $FAST test.c -lcrypto -o test && ./test ;;
    verify_test) gcc -O3 verify_time.c -lcrypto -lgmp -o verify_time && ./verify_time ../schnorr/vectors.out ;;
    verify_time) python3 ../machine.py "gcc -O3 -DTAPROOT verify_time.c, libsecp256k1 $(pkg-config --modversion libsecp256k1)" &&
                 gcc -O3 -DTAPROOT verify_time.c $(pkg-config --cflags --libs libsecp256k1) -lcrypto -lgmp -o verify_time && ./verify_time ;;
    stack_time)  python3 ../machine.py "g++ -O2 stack_time.cpp, OpenSSL $(pkg-config --modversion libcrypto)" &&
                 g++ -O2 stack_time.cpp -lcrypto -o stack_time && ./stack_time ;;
    generate)    python3 generate.py && cmp verify.csv "$here/vectors/verify.csv" && cmp verify_long.csv "$here/vectors/verify_long.csv" ;;
    compare)     if [ "$MODE" = timings ]; then python3 compare.py measure
                 else python3 compare.py && cmp "$FIGURES/frontier.svg" "$here/../figures/frontier.svg"; fi ;;
    *)           python3 "$1.py" ;;
  esac
}

run() {
  if ! (cd "$(dirname "$1")" && produce "$(basename "$1")") > "$1.new"; then echo "FAILED   $1"; return 1
  elif [ "$MODE" = timings ]; then echo "timed    $1"
  elif cmp -s "$1.out" "$1.new"; then echo "same     $1"
  else echo "DIFFERS  $1"; diff "$1.out" "$1.new" | head -n 10; return 1
  fi
}
export -f produce run

if [ "$MODE" = timings ]; then
  run validation/stack_time
  run frontier/compare
  if grep -q avx512vl /proc/cpuinfo; then run frontier/sensitivity
  else echo "skipped  frontier/sensitivity: no AVX-512"
  fi
  if pkg-config --exists libsecp256k1; then run frontier/taproot; run validation/verify_time
  else echo "skipped  frontier/taproot and validation/verify_time: pkg-config does not find libsecp256k1"
  fi
  run faest/measure
  run faest/keygen
  echo "The new timings.json is in $copy/frontier, and the new figure is $copy/frontier.svg"
else
  printf '%s\n' "$@" | xargs -n 1 -P "${JOBS:-4}" bash -c 'run "$0"'
  rm -r "$copy"
  echo "COUNT $# programs print their saved output"
fi
