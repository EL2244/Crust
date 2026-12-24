#!/bin/bash
# run.sh [directed|device|simulate]: builds and writes the .out files. Needs blake3, pycryptodome, numpy, clang, llvm-objdump, llvm-objcopy and an lld linker (LD).
set -e; cd "$(dirname "$0")"; LD=${LD:-ld.lld}
clang -O3 -maes -msse4.1 -shared -fPIC trial.c -o libtrial.so
for part in ${@:-directed device simulate}; do case $part in
directed) python3 directed.py 1200 > directed.out; python3 hostile.py > hostile.out; python3 memos.py 200 > memos.out;;
device) python3 device.py 40 > device.out
  clang --target=thumbv7em-none-eabi -mcpu=cortex-m4 -mfloat-abi=soft -ffreestanding -fno-builtin -fno-strict-aliasing -fomit-frame-pointer -w -DARM -Os -c device.c -o device.o
  "$LD" -T m4.ld device.o -o device.elf; python3 cycles.py device.elf cases.json > cycles.out;;
simulate) (for k in "dict(mu=['quick'])" "dict(A=1,g=2,mu=['wide','quick'])" "dict(E=2,L=0,life=40,wid=False,mu=['nocache','quick'])" "dict(life=0)" "dict(lm=True,A=1,mu=['quick','wide'])" "dict(mu=['nu1','quick'])" "dict(g=2,life=9,mu=['nu1','quick','wide','nocache'])" "dict(clear=False)" "dict(clear=False,lazy=True,t=1,q=40,mu=['wide'])"; do python3 simulate.py 40 70 "$k"; done
  python3 simulate.py 30 70 "dict(mu=['quick'])" c-payee c-change c-layout c-slot c-record c-entries c-feenote c-feecap c-chankeys c-place c-psi c-chanspend c-ownkey c-watch xfree noown nocm nopath nodig norewind noowe nohash noaudit live nodist anyht noplace c-watchedge
  python3 simulate.py 30 70 "dict(g=2,mu=['nu1','quick'])" nodist live) > simulate.out;;
*) echo "usage: run.sh [directed|device|simulate]" >&2; exit 2;;
esac; done
