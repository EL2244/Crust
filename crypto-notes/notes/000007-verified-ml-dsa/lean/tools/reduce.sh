#!/bin/sh
# reduce.sh SET WORK [leaky] [x64] [a64]: compiles Reduce.lean against the modules that build.py has built in WORK, and runs it.
# With all three it takes 40 to 130 minutes and up to 6 GB. reduce.txt holds the output for the three sets.
set -e
tools=$(dirname "$(realpath "$0")") set=$1 work=$(realpath "$2"); shift 2
export PATH=${LEANROOT:-$(cd "$tools" && lean --print-prefix)}/bin:$PATH
out=$work/run-$set; mkdir -p "$out"; ulimit -s 8000000
LEAN_PATH=$work/$set lean --tstack=1000000 -R "$tools" -c "$out/Reduce.c" "$tools/Reduce.lean"
# The copies need no code of the modules that they were taken from.
{ echo '#include <lean/lean.h>'; sed -n 's/^lean_object\* \(initialize_[A-Za-z0-9_]*\)(uint8_t builtin);$/\1/p' "$out/Reduce.c" | grep -v -E '^initialize_(Init|Std|Lean|Reduce)$' |
  sed 's/.*/lean_object* &(uint8_t b) { return lean_io_result_mk_ok(lean_box(0)); }/'; } > "$out/none.c"
leanc -O1 -o "$out/reduce" "$out/Reduce.c" "$out/none.c"
{ LEAN_STACK_SIZE_KB=8000000 "$out/reduce" "$@" || echo WRONG status; } | tee "$out/log"      # safe: the next line reads the log
grep -q '^end$' "$out/log" && ! grep -q WRONG "$out/log" && echo PASSED
