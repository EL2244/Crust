#!/bin/sh
# usage: sh run.sh   writes out/
. "$(dirname "$0")/../../keep.sh"
keep forms.txt python3 forms.py
