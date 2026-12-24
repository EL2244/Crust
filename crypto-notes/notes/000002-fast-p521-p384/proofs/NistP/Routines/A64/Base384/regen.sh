#!/bin/sh
# Writes the text, the parts and the certificates from the code; needs go, symx64, stagex and lanex.
set -e
here=$(cd "$(dirname "$0")" && pwd); code=${CODE:-$here/../../../../../code/small}; t=$(mktemp -d)
cp -r "$code"/. $t
(cd $t && MARKS=$t/marks.jsonl ARCH=aarch64 go run ./gen)
bare() { sed 's# */\*.*##' "$1/asm/machine_aarch64.S"; }
bare $t > $t/a; bare "$code" > $t/b; cmp $t/a $t/b      # marks change remarks only
python3 "$here/gen.py" $t
rm -r $t
