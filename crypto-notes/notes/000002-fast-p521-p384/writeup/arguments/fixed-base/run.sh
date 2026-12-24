#!/bin/sh
# usage: sh run.sh   writes out/
. "$(dirname "$0")/../../keep.sh"
keep checks.txt python3 checks.py
