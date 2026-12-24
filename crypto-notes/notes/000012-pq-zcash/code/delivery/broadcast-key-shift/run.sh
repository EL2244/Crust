#!/bin/sh
# Builds hop.c and runs it on the six parameter sets of sizes.out. BLAKE3 names the folder of the BLAKE3 C sources.
# Checks go to stdout (hop.out), times to stderr (hop_time.out).
set -e
gcc -O3 -march=native -D_GNU_SOURCE -I"$BLAKE3" -o hop hop.c "$BLAKE3"/blake3.c "$BLAKE3"/blake3_dispatch.c \
  "$BLAKE3"/blake3_portable.c "$BLAKE3"/blake3_*_x86-64_unix.S -lm
grep -m1 'model name' /proc/cpuinfo >&2
sed -n 's/^  hop.c arguments: //p' sizes.out | while read -r args; do ./hop $args; done
