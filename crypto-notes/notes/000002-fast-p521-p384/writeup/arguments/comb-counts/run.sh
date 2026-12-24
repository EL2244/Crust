#!/bin/sh
# usage: sh run.sh   writes out/; kernels.py needs numpy, scipy and a C compiler
. "$(dirname "$0")/../../keep.sh"
FORMULA_ROOTS=. python3 ../../../formulas/tools/check.py -q two-products two-products-shared
keep kernels.csv python3 kernels.py
keep counts.txt python3 counts.py
