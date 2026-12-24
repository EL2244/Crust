#!/bin/sh
# usage: sh run.sh   writes out/; needs sympy
. "$(dirname "$0")/../../keep.sh"
keep identities.txt python3 identities.py
keep plane_check.txt python3 ../../programs/plane_check.py
