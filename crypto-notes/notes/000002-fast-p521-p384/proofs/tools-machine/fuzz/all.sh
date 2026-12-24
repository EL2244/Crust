#!/bin/bash
# all.sh WORK: every run of README.md in a new directory; writes results.txt, or RECORD.  Fails if a run does not end, a text or form differs, or a control is missed.
set -eo pipefail; here=$(cd "$(dirname "$0")" && pwd); mkdir "$1"; w=$(cd "$1" && pwd); cd "$here"; export JOBS=${JOBS:-$(nproc)}
bash build.sh $w; python3 fuzz.py $w enum; python3 fuzz.py $w enum pairs; python3 fuzz.py $w mutate 50 1
{ echo "# Written by all.sh. texts: made; taken: by the parser; meant: with a meaning in the model; then those that each way assembles."
  as --version | sed -n 1p; gcc --version | sed -n 1p; clang --version | sed -n 1p; rustc --version | cut -d' ' -f1,2
  echo "enumerated $(wc -l < $w/enum.txt)"; cat $w/counts.txt; python3 report.py $w/found.jsonl; bash run_forms.sh $w; bash controls.sh $w; } | tee "${RECORD:-results.txt}"
