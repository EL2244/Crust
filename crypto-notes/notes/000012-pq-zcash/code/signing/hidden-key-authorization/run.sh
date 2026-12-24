#!/bin/sh
# Builds in ./build and runs the tests: run.sh sets | device | times | adaptive | linear_digest
set -e; S=$(cd "$(dirname "$0")" && pwd); B=${BUILD:-$S/build}; mkdir -p "$B"; cd "$B"
case $1 in
sets) for f in -DA256 -DNDW=8 -DNDW=4; do echo "== $f"; for p in scheme faults wire; do cc -O2 -w $f "$S/$p.c" -o $p; ./$p; done; done
  echo "== AES-256 blocks by OpenSSL"; printf 00112233445566778899aabbccddeeff00112233445566778899aabbccddeefe | xxd -r -p | openssl enc -aes-256-ecb -nopad -K 000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f | xxd -p -c 32;;
device) for f in -DA256 -DNDW=8 -DNDW=4; do echo "== $f"; cc -O2 -w $f "$S/scheme.c" -o scheme; ./scheme >/dev/null 2>&1
  clang --target=thumbv7em-none-eabi -mcpu=cortex-m4 -mfloat-abi=soft -O2 -w -ffreestanding -fno-builtin $f -c "$S/device.c" -o device.o
  ${LLD:-ld.lld} device.o -o device.elf; python3 "$S/emulate.py"; o=$(./scheme device.sig) || exit 1; printf '%s\n' "$o" | sed -n '$p'; done;;
adaptive) cc -O2 -w "$S/adaptive.c" -o adaptive; echo "== strategy 8 is a control that knows the key (one valid lane); the other ten cheat"; for s in 1 2 3 4 5 6 7 8 9 10 11; do ./adaptive $s 1; done;;
times) for f in -DA256 -DNDW=8 -DNDW=4; do echo "== $f"; cc -O2 -w $f "$S/scheme.c" -o scheme; ./scheme 2>&1 >/dev/null; done;;
linear_digest) cc -O2 -w "$S/linear_digest.c" -o linear_digest; for b in 0 64 1380 1420; do ./linear_digest $b; done;;
esac
