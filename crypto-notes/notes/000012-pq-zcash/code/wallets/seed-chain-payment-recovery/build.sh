#!/bin/sh
set -e; cd "$(dirname "$0")"; F="-O3 -w -march=native -mprefer-vector-width=512"
gcc -O2 -w -shared -fPIC -o writer/libdevice.so writer/device.c writer/mlkem.c
clang $F -shared -fPIC -DLIB reader/opening.c -o reader/libreader.so -lm
for p in opening row_sizes; do clang $F reader/$p.c -o reader/$p -lm; done
gcc -O1 -g -w -fsanitize=address,undefined -fno-sanitize-recover=undefined hostile/fuzz.c writer/device.c writer/mlkem.c -o hostile/fuzz
sh ../../shared/private-read/build.sh
