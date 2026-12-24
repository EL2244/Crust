#!/bin/sh
# checks.sh DIR: Lean's check of the frames, and of the relations of pay, mg, mv, wr and wc, on the files in DIR/twice,
# by the tool of the debt prototype
twice=$(cd "${1:?usage: checks.sh DIR}/twice" && pwd) || exit
python3 "$(dirname "$0")/../../../../lean/build.py" --exe keys/deferred-authorization-debts/tools/CheckDebts.lean "$twice" alone
