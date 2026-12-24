#!/bin/bash
# selftest.sh: Match.lean and Comparator, each alone, refuse a solution that differs from the challenge; the rules for Challenge hold.
set -euo pipefail
cd "$(dirname "$0")/../.."; w=$(mktemp -d); export LK_OFFLINE=1
refuse() { echo "comparator: selftest: $*" >&2; exit 1; }
tools/kernels.sh build > /dev/null
mkdir -p $w/tools $w/lean/{.lake,Challenge,Sylvanite/{Spec,Proof/Math,Solution}}
cp -rL tools/{pkg,nixpkgs.nix,lk,jail,confined,Guard.lean,Plain.lean,Syntax.lean,syntax.py,syntax.allow,lint.py,pins.toml,kernels.sh,comparator} $w/tools/; ln -s $PWD/tools/kernels $w/tools/; cp lean/lake* lean/lean-toolchain $w/lean/
cd "$w"; sed -i '/^name /d' tools/comparator/imports.allow; c=lean/Challenge/A.lean s=lean/Sylvanite/Solution/A.lean
printf 'def Sylvanite.bound : Nat := 5\ndef Sylvanite.Other.bound : Nat := 9\n' > lean/Sylvanite/Spec/B.lean; echo 'def Sylvanite.bound : Nat := 6' > lean/Sylvanite/Proof/Math/B.lean; : > lean/Sylvanite/Proof/Math/C.lean
printf 'import Sylvanite.Spec.B\nnamespace Sylvanite.Claim\n/-- A claim. -/\ntheorem a (n : Nat) (h : n < 4) : n < bound :=\n  sorry\n\nend Sylvanite.Claim\n' > $c
sed 's/sorry/Nat.lt_trans h (by decide)/' $c > $s; echo 'import Challenge.A' > lean/Challenge.lean; echo 'import Sylvanite.Solution.A' > lean/Solution.lean
r=tools/comparator/run.sh; { tools/lint.py && tools/syntax.py && $r full; } > /dev/null || refuse "a good pair is refused"
cp target/comparator/names names
plant() { cp $1 keep; sed -i "$2" $1; ! cmp -s $1 keep || refuse "$2 changes nothing"
  tools/lk build Challenge Solution > /dev/null 2>&1 || refuse "$2 does not build"
  local t; for t in "${@:3}"; do cp names target/comparator/names; ! $t > out 2>&1 || refuse "$t accepts: $2"; [ -z "${WHY:-}" ] || head -1 out; done; echo "$2" >> ${PLANTS:-/dev/null}; cp keep $1; }
both=("$r quick" "$r judge A")
plant $s 's/n < 4/n < 3/' "${both[@]}"
plant $s 's/(h : n < 4)/& (_ : False)/' "${both[@]}"
plant $s 's/Nat.lt_trans.*/sorry/' "${both[@]}"
plant $s 's/Nat.lt_trans.*/x.elim/; s/^namespace.*/&\naxiom x : False/' "${both[@]}"
plant $s 's/by decide/by native_decide/' "${both[@]}"
plant $s 's/Spec.B/Proof.Math.B/' "${both[@]}"
plant $s 's/^theorem a/theorem b/' "${both[@]}"
plant $s 's/^theorem a/def a/' "${both[@]}"
plant $s 's/^namespace.*/&\ndef bound := 6/' "${both[@]}"
plant $s '1,$c import Challenge.A' "${both[@]}"
plant $c 's/^namespace.*/&\ndef x := 6/' "$r quick"
plant $c 's/^namespace.*/&\ntheorem x : True := trivial/' "$r quick"
plant $c 's/^end.*/theorem b : False :=\n  sorry\n\n&/' "$r quick"
plant $c 's/^end.*/theorem a._b : False :=\n  sorry\n\n&/' "$r quick"
plant $c 's/^end.*/def a.match_1 := 100\n&/' "$r quick"
plant $c 's/^namespace.*/&\nvariable (no : False)\ninclude no/' tools/lint.py
plant $c 's/^namespace.*/&\nvariable [Fact False]/; 1a import Mathlib.Basic.Logic.Basic' tools/lint.py
plant $c 's/^namespace.*/&\nvariable [Subsingleton Bool]/' tools/lint.py
plant $c 's|^namespace.*|&\n/- /-- Strong. -/ theorem a -/|' tools/lint.py
plant $c 's|^namespace.*|&\n-- /-- Strong. -/ theorem a|' tools/lint.py
plant $c '1a import Sylvanite.Proof.Math.C' "$r strict"
plant $c 's/n < bound/n < sorry/' tools/lint.py "${both[@]}"
plant $c 's/n < 4/n < eval% (2 + 2 : Nat)/; 1a import Mathlib.Tactic.Eval' tools/syntax.py
plant $c 's/^namespace.*/&\nlocal infix:50 " <+< " => Nat.lt/' tools/lint.py "$r quick"
plant lean/Sylvanite/Spec/B.lean '$a def Sylvanite.Claim.bound : Nat := 9' "$r quick"
plant $c 's/: n < bound/: open Other in n < bound/' "$r quick"
plant tools/comparator/imports.allow '$a name bound Sylvanite.bound' "$r quick"
plant lean/Solution.lean '$a theorem x : True := trivial' "$r quick"
cd /; rm -rf "$w"; echo "comparator: selftest OK"
