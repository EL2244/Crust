#!/bin/bash
# build.sh PRINT OUT NAME...: run.c on one print. Names: rust, which reads LIB (variants.sh rust), or CC-LEVEL (gcc-O1).
H=$(dirname "$(realpath "$0")"); I="-w -I$1/c $H/run.c -ldl"; O=$2; mkdir -p $O; shift 2
for v; do case $v in rust) gcc -O1 -DRUST $I -o $O/$v;; *) ${v%-*} -${v#*-} $I -o $O/$v;; esac; done
