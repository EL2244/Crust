#!/bin/sh
# check.sh PACKAGE_DIR: builds the package, reads the units out of the binaries, finds certificates, and checks the theorems.
set -e; here=$(cd "$(dirname "$0")" && pwd); pkg=$(cd "$1" && pwd); cd "$here/../../.."; export LAKE_ARTIFACT_CACHE=false
sh "$here/regen.sh" dump "$pkg"
lake build planesx pairsx stagex lanex svex triox triorx sixx
PATH=$PWD/.lake/build/bin:$PATH sh "$here/regen.sh" certs
rm -f -r .lake/build/lib/lean/NistP/GoSmall/Asm      # Lake does not see the files that these read
modules=$(cd "$here"; grep -l STATUS *.lean | sed 's/^/NistP.GoSmall.Asm./; s/.lean$//')
lake build $modules
python3 "$here/gate.py" $modules
