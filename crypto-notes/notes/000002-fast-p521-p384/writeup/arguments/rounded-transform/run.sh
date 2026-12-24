#!/bin/sh
# usage: sh run.sh   writes out/
. "$(dirname "$0")/../../keep.sh"
keep transform.txt python3 transform.py
