#!/bin/bash
# test.sh : sizes, soundness tests and hiding ranks of both sets at both degrees
set -e; cd "$(dirname "$0")"; for f in "" "--features d8"; do for s in c p; do for r in info test hide; do cargo run -q --release $f -- set=$s run=$r; done; done; done
