#!/bin/sh
# usage: sh run.sh   writes out/; needs clang, gcc for x86-64 and AArch64, on x86-64 qemu-user, and a nightly cargo with rust-src
. "$(dirname "$0")/../../keep.sh"
vary small.csv python3 small.py
vary rust.csv python3 rust.py
