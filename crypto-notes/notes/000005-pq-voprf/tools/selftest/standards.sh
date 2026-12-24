#!/bin/bash
# standards.sh: changes of the files of note 000014 are refused, in the source and in the compiled files.
set -euo pipefail
cd "$(dirname "$0")/../.."; root=$PWD; w=$(mktemp -d); n=$w/notes/note; mkdir -p $n/{tools,lean/.lake}; export LK_OFFLINE=1
refuse() { echo "standards: selftest: $*" >&2; exit 1; }
cp tools/{lk,jail,confined,lint.py,sources.py,standards.list,pins.toml,shadows.allow,Axioms.lean,Plain.lean,Guard.lean,Same.lean} $n/tools; cp lean/lake* lean/lean-toolchain $n/lean
for f in $(< tools/standards.list); do install -Dm644 $f $n/$f; done
eval "$(sed -n '/^standards() {/,/^}/p' tools/gate.sh)"; cd "$n"; b=$(grep Standards/Basic.lean tools/standards.list); tools/lk env true
# A copy of the built package takes the place of the link, with lk kept from renewing it.
cp -rL lean/.lake/standards $w/built; rm lean/.lake/standards; ln -s $w/built lean/.lake/standards; sed -i '/readlink .lake/d' tools/lk; o=$w/built/.lake/build/lib/lean/Standards/Basic.olean; cp $o $w/good
# compiled COMMAND...: runs it over the compiled form of the changed file.
compiled() { local rc=0; rm "$o"; LK_GUARD= tools/lk env lean -DautoImplicit=false -R $(realpath ${b%/*/*}) $(realpath $b) -o $o > /dev/null || touch $w/broken
  "$@" || rc=1; rm "$o"; cp $w/good $o; return $rc; }
axioms() { tools/lk env lean --run ../tools/Axioms.lean Standards.Basic; }
plant() { cp $b keep; sed -i "$1" $b; ! cmp -s $b keep || refuse "$1 changes nothing"; ! ("${@:2}") > /dev/null 2>&1 || refuse "accepted: $1"
  [ ! -e $w/broken ] || refuse "$1 does not compile"; echo "$1" >> ${PLANTS:-/dev/null}; cp keep $b; }
{ tools/sources.py standards && tools/lint.py && compiled axioms && compiled tools/lk plain true && (standards); } > /dev/null || refuse "a good tree is refused"
plant '$a -- x' tools/sources.py standards
plant '$a #eval 1' tools/lint.py
plant '$a attribute [instance high] instLTNat' tools/lint.py
plant '$a macro_rules | `(1 + 1) => `(3)' tools/lint.py
plant '$a instance Standards.le : LE Nat := ⟨fun _ _ => True⟩' compiled axioms
plant '$a attribute [instance high] instLTNat' compiled axioms
plant '$a attribute [coe] Standards.mod' compiled tools/lk plain true
plant '$a def Standards.x := 1' compiled standards
cd /; rm -rf "$w"; echo "standards: selftest OK"
