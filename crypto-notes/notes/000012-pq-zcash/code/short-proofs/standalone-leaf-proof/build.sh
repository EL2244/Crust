#!/bin/sh
# Builds one program for each parameter set, in build/.
cd "$(dirname "$0")" && mkdir -p build || exit 1
echo ${@:-$(sed -n 's/.*defined(SET_\(.*\))/\1/p' sets.h)} | tr ' ' '\n' | xargs -P "$(nproc)" -I @@ \
    ${CC:-gcc} -O2 -march=native -fno-strict-aliasing -Wall -Wno-unused-function -Wno-missing-braces -DSET_@@ main.c -o build/@@
