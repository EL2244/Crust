#!/bin/sh
# sh test_open.sh DIR [slots ...] : builds test_open in DIR and runs it (all formats take 9 GB of memory)
set -e
here=$(dirname "$0"); dir=${1:?usage: sh test_open.sh DIR [slots ...]}; shift; mkdir -p "$dir"
python3 "$here/formats.py" > "$dir/formats.h"
gcc -O3 -march=native -fno-strict-aliasing -fopenmp -I"$here" -I"$here/../binary-kernels" -I"$dir" "$here/test_open.c" -o "$dir/test_open"
"$dir/test_open" "$@"
