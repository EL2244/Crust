# Shared by x86.sh and a64.sh, which set arch. The model, its test programs and run.sh are those of note 000015; BIN names the built programs,
# JOBS the number of processes.
set -o pipefail; here=$(cd "$(dirname "$0")" && pwd); asm=$here/../../code/asm; model=$here/../../../000015-processor-model
[ "$BIN" ] || { (cd "$model/lean" && lake build difftest difftest64 crosscheck xcheck64 shown > /dev/null) || exit 1; BIN=$model/lean/.lake/build/bin; }
export BIN=$(realpath $BIN); cd "$here/.." && t=$(mktemp -d) || exit 1; trap 'rm -r "$t"' EXIT; e=0
# agree NAME LIST N PART..: run.sh on LIST; "used" takes 2 N states for each line. A line that no state compares is a failure.
agree() { echo "$1"; USED=$2 N=$3 bash $model/test/run.sh $arch "${@:4}" | tail -n +2 | tee $t/out || e=1; ! sed '/^control/q' $t/out | grep -q 'no state compared' || e=1; }
processor() { agree 'forms of the files' $t/forms 50 used control; agree 'lines of the files' $1 6 used; }
# table: the table of instructions; as controls, a kind of instruction is left out, and no line shows anything
table() { $BIN/shown $arch $t/lines > $t/shown && python3 $here/tables.py $arch $t/shown || e=1
  for c in '/^(ret|tbl)/d' 's/\t[a-zA-Z ]+\t/\t\t/'; do python3 $here/tables.py $arch <(sed -E "$c" $t/shown) > /dev/null && e=1 || echo "  control seen: $c"; done; }
# wrong NAME SED COMMAND..: COMMAND has to fail when the assemblers get the files changed by SED
wrong() { mkdir -p "$t/w"; rm -f "$t"/w/*; for c in $WRAP; do printf '#!/bin/bash\na=(); for x; do case $x in *.S) y=$(mktemp -d -p %s)/${x##*/}; sed -E "$EDIT" $x > $y; x=$y;; esac; a+=("$x"); done\nexec %s "${a[@]}"\n' $t $(command -v $c) > $t/w/$c; chmod +x $t/w/$c; done
  if EDIT=$2 PATH=$t/w:$PATH "${@:3}" > $t/wrong.out 2>&1 || grep -qE 'FAILED|Traceback' $t/wrong.out; then echo "  control missed: $1"; e=1; else echo "  control seen: $1"; fi; }
