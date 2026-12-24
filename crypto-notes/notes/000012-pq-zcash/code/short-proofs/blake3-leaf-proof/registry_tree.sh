#!/bin/sh
# Proves 1,024 payments, merges them in the registry design's tree and wraps the result, three times, on one thread.
B=${BIN:-$(dirname "$0")/../../shared/blake3-proof/target/release}
# The allocator keeps freed memory, as it would in a long-running prover.
export MALLOC_ARENA_MAX=1 MALLOC_MMAP_MAX_=0 MALLOC_TRIM_THRESHOLD_=17179869184
grep -m1 'model name' /proc/cpuinfo | sed 's/.*: //'
for i in 1 2 3; do RAYON_NUM_THREADS=1 "$B"/bench S 2 2 auto wide 1024 2>/dev/null || exit; done
