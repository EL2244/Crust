#!/usr/bin/env bash
# Reads the machine code of the libraries of this workspace, and fails on a function that computes in floating point unless
# tools/float.txt names it (tools/ct/float at the root; x86-64 or AArch64). The experiments, the harness and the crates
# that declare no secret are left out. FLOAT_CPU names another processor to build for.
set -eu -o pipefail
cd "$(dirname "$0")"
out=${CARGO_TARGET_DIR:-target}/float${FLOAT_CPU:+-$FLOAT_CPU}
left=$(cargo tree --workspace --locked --depth 0 --prefix none --format '{p}' | sed -n 's/^\([^ ]*\) v[^ ]* .*(\(\/[^)]*\))$/\1 \2/p' |
  while read -r crate dir; do
    if [[ $dir =~ /(experiments/[^/]*|harness|yardsticks)$ ]] || grep -q '^no-secret' "$dir/Cargo.toml"; then echo "--exclude $crate"; fi
  done)
rm -f "$out"/release/*.rlib*
cargo build -q --locked --release --workspace --lib $left --target-dir "$out" ${FLOAT_CPU:+--config "target.'cfg(all())'.rustflags=['-Ctarget-cpu=$FLOAT_CPU']"}
ls "$out"/release/*.rlib | xargs -P "${JOBS:-4}" -I@ sh -c 'python3 ../../../tools/ct/float/float.py --accept tools/float.txt @ > @.log; :'
cat "$out"/release/*.rlib.log | awk -v want="$(ls "$out"/release/*.rlib | wc -l)" '/^FAIL/ { print } /^[0-9]+ instructions/ { n++; all += $1; bad += $3; named += $(NF - 2) }
  END { print "COUNT " n " libraries, " all " instructions, " named " functions with public operands"; exit bad || n != want }'
