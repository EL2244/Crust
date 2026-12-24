#!/bin/bash
# search.sh [jobs [first [last]]] : runs the searches in searches.txt (after build.sh sample-length), and prints search.out.
# A line there has a name, the program and the options. A named search writes ../shapes/recursive-design-NAME.txt.
cd "$(dirname "$0")" || exit 1; W=$(mktemp -d) || exit 1; trap 'rm -r "$W"' EXIT; export W
one() { i=$1; name=$2; p=$3; shift 3
 [ $p = sent ] && a="1957 10698 22546 63231 exports=1320" || a="2087 11118 23279 66999 exports=178"
 echo "$name $p $* | $(python3 search.py $a mask=0 "$@" out="$W/$i.shape" 2>&1 | tail -n 1 | cut -d' ' -f3-)" > "$W/$i.line"
 [ -f "$W/$i.shape" ] || { echo "search $i failed; run build.sh sample-length first" >&2; exit 1; }
 [ $name = - ] || { echo "# search.py $a mask=0 $*"; cat "$W/$i.shape"; } > ../shapes/recursive-design-$name.txt
 [ -z "$KEEP" ] || cp "$W/$i.shape" "$KEEP/$i"
}
export -f one
cat -n searches.txt | sed -n "${2:-1},${3:-\$}p" > "$W/list"; [ -s "$W/list" ] || exit 1
head -n 1 "$W/list" | xargs -L1 bash -c 'one "$@"' - || exit 1  # fills the table of sample lengths
tail -n +2 "$W/list" | OMP_NUM_THREADS=3 xargs -r -P ${1:-4} -L1 bash -c 'one "$@"' - || exit 1
for i in $(cut -f1 "$W/list"); do cat "$W/$i.line"; done
