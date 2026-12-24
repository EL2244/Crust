#!/bin/bash
# rows for g seats of a format: calls, layout check, honest witness; census of forced errors; hashed words; false witnesses
cd "$(dirname "$0")" || exit 1; B=build; export TOOLS=$B
[ -x $B/layout_check ] || { echo "run build.sh first" >&2; exit 1; }
for x in "85 1" "85 2" "85 6" "85 14" "86 1" "86 2" "86 7" "86 14" "87 1" "87 2" "87 14" "89 1" "89 2" "89 14"; do set -- $x; python3 rows.py $B/$1.json $2 $B/$1-$2.txt > /dev/null || exit 1; rm -rf "${B:?}/o$1-$2"
  l=$(WV=$B/$1.so bash ../../../shared/row-layout/lay.sh $B/$1-$2.txt $B/o$1-$2 16000) || exit 1
  echo $x $l "|" $($B/layout_check $B/o$1-$2) "|" $(HID=$([ $1 = 89 ] && echo 1) python3 honest.py "$PWD/$B/o$1-$2" $B/$1.so $2); done > rows.out
for f in 85 86 87; do echo format $f; $B/census "$PWD/$B/o$f-1" "$PWD/$B/$f.so" 1 100 || exit 1; done > census.out; { echo format 89; HS=1 $B/census "$PWD/$B/o89-1" "$PWD/$B/89.so" 1 0 || exit 1; } >> census.out
for f in 85 86 87 89; do for g in 1 2 3 14; do python3 hashed_words.py rows.py $B/$f.json $g || exit 1; done; done > hashed_words.out
set -o pipefail; for f in 85 87; do python3 false_witness.py $f 2>&1 | paste - - | sed 's/ (mode 2)//' || exit 1; done > false_witness.out
