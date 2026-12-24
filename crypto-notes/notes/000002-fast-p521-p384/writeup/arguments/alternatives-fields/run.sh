#!/bin/sh
# usage: sh run.sh   writes out/
. "$(dirname "$0")/../../keep.sh"
keep scalar.txt python3 scalar.py
keep vector.csv python3 vector.py
