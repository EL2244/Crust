#!/bin/bash
# build.sh PRINT OUT NAME...: run.c on one print. Names: asan, lib (entries from the library in LIB), or CC-LEVEL (gcc-O2, clang-O3).
set -e; H=$(dirname "$(realpath "$0")"); I="-w -I$1/c $H/run.c -ldl"; O=$2; mkdir -p $O; shift 2
for v; do case $v in
  asan) clang -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all $I -o $O/$v;; lib) gcc -O1 -DLIBRARY $I -o $O/$v;; *) ${v%-*} -${v#*-} $I -o $O/$v;; esac; done
