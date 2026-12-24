#!/bin/bash
# test.sh: runs the crate's tests on a copy built with madd.py, but for those that compare the routines'
# bytes and text with those of the crate. Needs a processor with AVX-512 VNNI and VAES.
set -euo pipefail
note=$(cd "$(dirname "$0")/../.." && pwd)
grep -qw avx512_vnni /proc/cpuinfo && grep -qw vaes /proc/cpuinfo || { echo "SKIP no AVX-512 VNNI and VAES"; exit; }
copy=$(mktemp -d)
trap 'rm -rf "$copy"' EXIT
tar -C "$note" -c --exclude target --exclude .lake code lean | tar -C "$copy" -x
python3 "$note/bench/alt/madd.py" "$copy/code"
cd "$copy/code"
cargo test --locked --release --tests -- --skip linked_bytes_are_the_proved_ones \
  --skip a_routine_is_called_only_with_the_features_of_its_text
cargo test --locked --release --lib liboqs_in_full -- --ignored
