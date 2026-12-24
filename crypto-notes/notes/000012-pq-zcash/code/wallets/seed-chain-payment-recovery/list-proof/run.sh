#!/bin/sh
# Writes the .out files. About five minutes on one core, and 1.4 GB of memory.
set -e; cd "$(dirname "$0")"; cargo build --release -q; B=target/release
$B/counts > counts.out
cargo test --release -q --test faults -- --test-threads=1 --nocapture | sed 's/^\.*//; s/; finished.*//; /^$/d' > faults.out
# rate, units, junk, share of fat junk. Junk fills the blocks with bundles of 1 or 4 groups, or (3) of all sizes. The first run warms up
(grep -m1 'model name' /proc/cpuinfo; $B/units 10,2 10,1 10,1 10,1 10,8 1,1 1,32 6.3,1 30,1 100,1 10,1,1,0 10,1,3,0 10,1,4,0 2>&1) > units.out
