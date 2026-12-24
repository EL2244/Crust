#!/bin/bash
# aggregate-forms.sh [tables | CASE ...]: runs tests on samples of four two-layer forms, as compiled code and with planted faults.
# It applies ../code/prototypes/aggregate-tables/tables.patch to a copy of ../code, whose prover then makes aggregates of each
# form at the least size class and writes their tables. AggregateTables.lean tests those of the fast set at the lists of aggregate-lists.last. AggregatePairs.lean
# tests the header of the ring form's sample and the commitment to the table for unregistered keys (cases 0 to 6), on streams
# that are SHA-512 hashes as the specifications derive them. With no argument both programs run whole. The modules that import
# no library are compiled to native code first. The script needs cargo and patch. It prints the sums of the files, and
# each program prints pass if the samples pass and each fault is refused. It exits with 0 if both do.
set -uo pipefail
tables=yes pairs=yes
if [ "$*" = tables ]; then pairs=; shift; elif [ $# -gt 0 ]; then tables=; fi
for c in "$@"; do [[ $c == [0-6] ]] || { echo "no case $c: the cases are 0 to 6"; exit 2; }; done
work=$(mktemp -d) || exit 2; trap 'rm -rf "$work"' EXIT
cd "$(dirname "$0")/.." || exit 2
top=$PWD; d=$work/files; mkdir "$d"
tar -c -C .. --exclude=target --exclude=code/calc code | tar -x -C "$work" || exit 2
(cd "$work/code" && patch -s -p1 < prototypes/aggregate-tables/tables.patch &&
  TABLES=$d cargo run -q --release --target-dir "$work/target" -p aggregate --example dump-tables) || exit 2
(cd "$d" && grep -E ' (16|17|61|109)\.trw$' "$top/run/aggregate-lists.last" | sha256sum -c --quiet) || exit 2
python3 - "$d" <<'END' || exit 2
import hashlib, sys
d = sys.argv[1]
le = lambda x, n: x.to_bytes(n, "little")
sha = lambda label, body: hashlib.sha512(label.ljust(128, b"\0") + body).digest()
stream = lambda label, n, body: b"".join(sha(label, le(j, 4) + le(n, 4) + body) for j in range(807))[:51600]
for i in range(4):
    address = hashlib.shake_256(open(f"{d}/key{i}", "rb").read()).digest(8)
    open(f"{d}/pair{i}", "wb").write(stream(b"aggregate/ring-pair", 1, address))
salt = sha(b"aggregate/any-salt", le(0, 8))[:56]
for x in range(16, 64): open(f"{d}/slot{x}", "wb").write(stream(b"aggregate/any-pair", 8, salt + le(x, 8)))
open(f"{d}/table.salt", "wb").write(salt[:40] + bytes([salt[40] & 0xe0]) + salt[41:])
END
programs="run/AggregateTables.lean run/AggregatePairs.lean"
lake build $(awk '/^import/ {print "+" $2}' $programs) > "$work/log" 2>&1 || { tail "$work/log"; exit 2; }
python3 - $programs > "$work/native" <<'END' || exit 2
import os, re, sys
seen = {}
home = lambda m: '../../000014-standards/lean/' if m.split('.')[0] in ('Standards', 'Forms') else ''
imports = lambda f: re.findall(r'(?m)^import (\S+)', open(f).read())
def plain(m):  # the module and all that it imports lie in this development or in note 000014
    if m not in seen:
        f = home(m) + m.replace('.', '/') + '.lean'
        seen[m] = os.path.exists(f) and all([plain(i) for i in imports(f)])
    return seen[m]
for f in sys.argv[1:]:
    for i in imports(f): plain(i)
print('\n'.join(home(m) + '.lake/build/ir/' + m.replace('.', '/') + '.c' for m in seen if seen[m]))
END
xargs lake env leanc -O3 -DNDEBUG -DLEAN_EXPORTING -shared -fPIC -o "$work/tests.so" < "$work/native" || exit 2
(cd "$d" && sha256sum {16,17,61,109}.trw {18,19,63,111}.{table,aggregate,key} {18,19,63}.header 111.{salt,id,top} key? signature? table.salt)
ulimit -s unlimited
run() { lake env lean --load-dynlib="$work/tests.so" --tstack=900000 --run "$@"; }
[ -z "$tables" ] || run run/AggregateTables.lean "$d" run/aggregate-sample.table || exit 1
[ -z "$pairs" ] || run run/AggregatePairs.lean "$d" "$@"
