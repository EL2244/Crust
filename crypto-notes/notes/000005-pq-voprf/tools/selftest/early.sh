#!/bin/bash
# early.sh: with early.rs in code/tokens, Early.lean proves that the claim ct refuses it for what it declassifies, and for nothing else.
set -euo pipefail
cd "$(dirname "$0")/../.."; root=$PWD; w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
tools/lk build Sylvanite.Proof.Leak.Said.Tokens Sylvanite.Proof.Impl.Tokens.Mac Sylvanite.Spec.Claims.Call > $w/log 2>&1 || { tail $w/log; exit 1; }
git ls-files -co --exclude-standard Cargo.toml Cargo.lock rust-toolchain.toml code tools 'lean/lake*' lean/lean-toolchain lean/Sylvanite/{TCB,Gen} | tar cf - -T - | tar xf - -C $w
cp tools/selftest/early.rs $w/code/tokens/src/; echo 'pub mod early;' >> $w/code/tokens/src/lib.rs; printf 'core\ntokens\n' > $w/tools/verified-crates
(cd "$w"; tools/translate.sh > log) || { tail $w/log; exit 1; }
mkdir $w/lib; cp -rs $root/lean/.lake/build/lib/lean/. $w/lib
l() { tools/lk env bash -c 'cd $0; LEAN_PATH=$0/../lib:$LEAN_PATH exec lean "$@"' $w/lean "$@"; }
l Sylvanite/Gen/Tokens/Early.lean -o $w/lib/Sylvanite/Gen/Tokens/Early.olean
[ $(l $root/tools/selftest/Early.lean | tee $w/log | grep -c 'axioms: .propext, Classical.choice, Quot.sound.$') = 2 ] || { cat $w/log; echo "early: selftest: not proved"; exit 1; }
echo early >> ${PLANTS:-/dev/null}; echo "early: selftest OK"
