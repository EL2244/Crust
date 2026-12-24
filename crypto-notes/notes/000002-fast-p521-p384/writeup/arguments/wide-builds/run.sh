#!/bin/sh
# usage: sh run.sh   writes out/; needs clang, gcc and an x86-64 host
. "$(dirname "$0")/../../keep.sh"
needs
vary wide.txt python3 wide.py
