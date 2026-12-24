#!/bin/bash
# aggregate-register.sh [CASE ...]: runs the test on registration that Aggregate.Honest.Sample.Served takes, on the sample's
# three keys, salt and header, with seven planted faults (see AggregateRegister.lean). The streams are the SHA-512 hashes of
# the addresses, as the specification of two layers derives them. The module that hashes the tree imports no library, so it is
# compiled to native code first. The script prints pass and exits with 0 if the sample passes and each fault is refused.
set -uo pipefail
for c in "$@"; do [[ $c == [0-7] ]] || { echo "no case $c: the cases are 0 to 7"; exit 2; }; done
work=$(mktemp -d) || exit 2; trap 'rm -rf "$work"' EXIT
cd "$(dirname "$0")/.." || exit 2
lake build Aggregate.Honest.Statement.Served > "$work/log" 2>&1 || { tail "$work/log"; exit 2; }
tree=$(lake env printenv LEAN_PATH) || exit 2
home=$(lean --print-prefix) || exit 2 # the release that this folder names, also for calls in other folders
export LEAN_PATH=$tree PATH=$home/bin:$PATH
leanc -O3 -DNDEBUG -DLEAN_EXPORTING -shared -fPIC -o "$work/tree.so" .lake/build/ir/Aggregate/Honest/Statement/RegistrationTest.c || exit 2
ulimit -s unlimited
lean --run run/AggregateRegister.lean keys "$work" || exit 2
python3 - "$work" <<'END' || exit 2
import hashlib, sys
for i in range(3):
    a = hashlib.shake_256(open(f"{sys.argv[1]}/key{i}", "rb").read()).digest(8)
    head = b"aggregate/matrix".ljust(128, b"\0")
    block = lambda j: hashlib.sha512(head + j.to_bytes(4, "little") + (1).to_bytes(4, "little") + a).digest()
    open(f"{sys.argv[1]}/stream{i}", "wb").write(b"".join(block(j) for j in range(906))[:57936])
END
(cd "$work" && sha256sum key? stream?)
lean --load-dynlib="$work/tree.so" --tstack=100000 --run run/AggregateRegister.lean test "$work" "$@"
