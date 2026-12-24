#!/bin/sh
# Rewrites against_set.out, costs.out and table.out. Needs about 4 GB and ten minutes on one core.
set -e
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native"
r() { cargo run -q --release --manifest-path ../../../shared/sealed-cells/Cargo.toml -p sc-trie --bin "$@" 2>/dev/null; }
r against_set 140000 > against_set.out
{
  echo "# $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2), one core"
  for part in "fit 26" synthetic "holder 26" "growth 22" flood; do echo "## $part"; r costs $part; done
} > costs.out
python3 table.py > table.out
