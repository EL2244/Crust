#!/bin/sh
# The share of proving time, on one core, that goes to rounds N1 and N2 (the laps skip and zero), for two merges
# and the block proof of the 128 kB variant on plain calls.
set -e
cd "$(dirname "$0")/../../shared/recursive-proof"
RUSTFLAGS="-C target-cpu=native" cargo build -q --release --bin cycle
for run in 1 2 3; do
  laps=$(PLAIN=1 LAPS=1 RAYON_NUM_THREADS=1 target/release/cycle cube 2>&1)
  printf '%s\n' "$laps" | awk -F'[ |]+' '
    /^table .*(mg|seal): / { front = 0; for (i = 1; i < NF; i++) if ($i ~ /^(skip|zero)$/) front += $(i + 1)
      printf "%s N1 and N2 %.0f ms of %.0f ms, %.1f%%\n", $(NF - 2), front, 1000 * $(NF - 1), front / (10 * $(NF - 1)) }'
done
