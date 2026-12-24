#!/bin/bash
# run_forms.sh WORK: the forms of "fuzz.py enum" that GNU as assembles, on this processor against the model, in 24 states each (test/run.sh of note 000015).
set -eo pipefail; here=$(cd "$(dirname "$0")" && pwd); cd "$1"; mkdir -p tmp; export TMPDIR=$PWD/tmp
grep -v -P '^(?!lea).*T\(%rip\)' enum.txt > all.s; printf 'T:\nD:\n' >> all.s      # an access at T would hit the code
{ as -o /dev/null all.s 2>&1 || :; } | sed -n 's/^all.s:\([0-9]*\): .*/\1/p' > refused.txt; head -n -2 all.s | awk 'NR==FNR {bad[$1]; next} !(FNR in bad)' refused.txt - > forms.txt
BIN=$PWD/.lake/build/bin USED=$PWD/forms.txt N=12 bash "$here/../../../../000015-processor-model/test/run.sh" x86 used | sed 's/^forms that the notes use/enumerated forms/'
