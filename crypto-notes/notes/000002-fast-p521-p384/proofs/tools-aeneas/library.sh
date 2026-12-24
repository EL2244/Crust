#!/bin/bash
# library.sh [ARCHIVE LATER]: lays Aeneas's Lean library at .lake/packages/aeneas: backends/lean of the first commit below, ported to Lean 4.34.1 by lean-4.34.1.edits,
# which takes some lines from the second, Aeneas's own move to a later Lean.  ARCHIVE and LATER are GitHub's archives of the commits; without them, they are downloaded.
set -euo pipefail
commit=86158eb2e18944c5225959712efb96bce188f40d; sum=24317903f239d8546bca1b7ee2863be556c3fc185c9b1a7d778749bc740a3cb5
later=73b7cf9f7442c5aba550c224bd7fd212d39ba32f; latersum=4fda858bcc51a4b664b8b4e4a502e8e2dd0eea9c159eb256c2823a95eea7e556
a=; b=; [ $# = 0 ] || { a=$(realpath "$1"); b=$(realpath "$2"); }; cd "$(dirname "$0")/.."; d=.lake/packages/aeneas; stamp="$commit $(sha256sum < tools-aeneas/lean-4.34.1.edits)"
[ "$(cat $d/laid 2> /dev/null)" != "$stamp" ] || exit 0
fetch() {      # folder, commit, hash of the files, archive
  rm -rf $1; mkdir -p $1
  { [ -z "$4" ] && curl -fsSL https://github.com/AeneasVerif/aeneas/archive/$2.tar.gz || cat "$4"; } | tar xz -C $1 --strip-components=3 aeneas-$2/backends/lean
  [ "$(cd $1; find . -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum)" = "$3  -" ] || { echo "not the library of $2"; exit 1; }
}
fetch $d $commit $sum "$a"; fetch $d.later $later $latersum "$b"
python3 tools-machine/edit.py tools-aeneas/lean-4.34.1.edits $d $d.later; rm -rf $d.later
python3 -c 'import json; m = json.load(open("lake-manifest.json")); m["name"] = "aeneas"; m["packages"] = [p for p in m["packages"] if p["name"] != "aeneas"]; json.dump(m, open("'$d'/lake-manifest.json", "w"))'
echo "$stamp" > $d/laid
