#!/bin/bash
# selftest.sh [kernels]: claims.py accepts new proofs and unrelated edits and refuses changed statements;
# with "kernels", every kernel refuses a false theorem in an export.
set -euo pipefail
cd "$(dirname "$0")/../.."; root=$PWD; w=$(mktemp -d); export LK_OFFLINE=1
refuse() { echo "pins: selftest: $*" >&2; exit 1; }
tools/kernels.sh build >/dev/null
mkdir -p $w/tools $w/lean/{Challenge,.lake,Sylvanite/{Gen,Solution,TCB/Lib,Witness,Spec}} $w/tools/coverage target/kernels $w/target
cp -rL tools/{lk,jail,confined,Guard.lean,Plain.lean,Print.lean,claims.py,pins.toml,kernels.sh,kernels} $w/tools/; cp lean/lake* lean/lean-toolchain $w/lean/
cd "$w"
m=lean/Sylvanite/M.lean; printf 'import Aeneas\ndef sylvanite_ct.match_m (x : Nat) := x + 1\n' > $m
printf 'import Sylvanite.M\ndef sylvanite_core.k : Nat := 3
def sylvanite_core.f (x : Nat) : Aeneas.Std.Result Nat := .ok (sylvanite_ct.match_m x)\n' > lean/Sylvanite/Gen/K.lean
f=lean/Sylvanite/Solution/A.lean; cat > $f <<'EOF'
import Mathlib.Order.Fin.Basic
import Sylvanite.Gen.K
namespace Sylvanite.Claim
-- here
inductive Move | stay | step (n : Nat)
structure Good (n : Nat) : Prop where
  pos : 0 < n
  odd : n % 2 = 1
def cost : Move → Nat | .stay => 1 | .step n => n + 2
def top : Fin 8 := ⟨5, by omega⟩
def bound : Nat := top.val + sylvanite_core.k + 1
theorem main (m : Move) (h : cost m ≤ 2) (_f : sylvanite_core.f 0 = .ok 1) : cost m < bound ∧ Good 3 := ⟨by simp [bound, top]; omega, by decide, by decide⟩
end Sylvanite.Claim
EOF
printf '/-- A. About: b. Model: c. -/\ntheorem main : True := sorry\n' > lean/Challenge/A.lean
l=lean/Sylvanite/TCB/Lib/L.lean v=lean/Sylvanite/Witness/W.lean o=lean/Sylvanite/Spec/O.lean
echo 'theorem Sylvanite.l : 1 < 2 := by decide' > $l; printf 'theorem Sylvanite.w : 1 < 2 := by decide\ndef Sylvanite.wd := 1\n' > $v
printf 'theorem Sylvanite.c : 1 < 2 := by decide\ntheorem Sylvanite.step : 1 < 3 := by decide\ntheorem Sylvanite.top : 1 < 3 ∨ False := .inl Sylvanite.step\n' > $o
printf 'theorem Sylvanite.d : 1 < 4 := by decide\ndef Sylvanite.q := 6\ntheorem Sylvanite.e : 1 < Sylvanite.q := by decide\n' >> $o
printf 'Sylvanite.d\nSylvanite.e\nunder Sylvanite.q\n' > lean/cited.txt
echo 'proved X : Sylvanite.c : f' > tools/coverage/a.list
check() { tools/lk build >/dev/null 2>&1 || refuse "the planted tree does not build"; tools/claims.py lock >/dev/null 2>&1; }
tools/lk build >/dev/null; tools/claims.py update >/dev/null; check || refuse "a good tree is refused"
try() { cp $2 keep; sed -i "$3" $2; ! cmp -s $2 keep || refuse "$3 changes nothing"
  if check; then [ $1 = same ] || refuse "accepted: $3"; else [ $1 = differs ] || refuse "refused: $3"; echo "$3" >> ${PLANTS:-/dev/null}; fi; cp keep $2; }
try same $f 's/by decide, by decide/Nat.succ_pos _, rfl/'
try same $f 's/⟨5, by omega⟩/⟨5, Nat.lt_of_sub_eq_succ rfl⟩/'
try same $f 's/^def cost/def other : Move → Nat | .stay => 0 | .step _ => 1\n&/'
try differs $f 's/cost m ≤ 2/cost m ≤ 1/'
try differs $f 's/(h : cost/(_no : False) (h : cost/'
try differs $f 's/^theorem main/variable (no : False) in include no in\n&/'
try differs $f 's/k + 1/k + 2/'
try differs $f 's/⟨5,/⟨6,/'
try differs $f 's/| .stay => 1/| .stay => 0/'
try differs $f 's/n % 2 = 1/n % 1 = 0/'
try differs $f 's/| stay | step (n : Nat)/| step (n : Nat) | stay/'
try differs $f 's/^theorem main/local instance : LE Nat := ⟨fun _ _ => False⟩\n&/; s/by simp .bound, top.; omega/h.elim/'
try differs $f 's/^-- here/def sylvanite_core.k : Nat := 9/'
try differs $f 's/^-- here/def _root_.sylvanite_core.j : Nat := 3/; s/sylvanite_core.k/sylvanite_core.j/'
try differs $f 's/theorem main/theorem main2/'
try differs $f 's/theorem main/def main/'
try differs lean/Sylvanite/Gen/K.lean 's/3/4/'
try same lean/Sylvanite/Gen/K.lean 's/match_m x/match_m (x + 0)/'
try differs $m 's/x + 1/x + 2/'
try differs lean/pins.lock '$a Sylvanite.Claim.absent 0'
try differs lean/claims.txt 1d
try differs lean/Challenge/A.lean '$a /-- A. About: b. Model: c. -/\ntheorem absent : True := sorry'
for x in $l $v; do try differs $x 's/1 < 2/1 < 3/'; done
try differs $v 's/wd := 1/wd := 2/'
try differs $o 's/c : 1 < 2/c : 1 < 3/'
try differs $o 's/∨ False/∨ True/'
try differs $o '/top/d'
try differs $o 's/1 < 4/1 < 5/'
try same $o 's/step/stair/g'
for x in $l tools/coverage/a.list; do cp $x keep; : > $x; ! tools/claims.py update > /dev/null 2>&1 || refuse "an empty group is pinned"; cp keep $x; done
cp lean/cited.txt keep; sed -i '/Sylvanite.e/d' lean/cited.txt; ! tools/claims.py update > /dev/null 2>&1 || refuse "a quoted definition is under no cited theorem"
echo quoted >> ${PLANTS:-/dev/null}; cp keep lean/cited.txt
# After an update, a statement or definition whose source hides an instance is listed.
cp lean/pins.lock lock; cp lean/claims.json json
listed() { cp $f keep; sed -i "$2" $f; tools/claims.py update >/dev/null && grep -q "^hidden .*$1" lean/pins.lock || refuse "a hidden instance is not listed: $2"
  cp keep $f; cp lock lean/pins.lock; cp json lean/claims.json; }
listed main 's/(h : cost m ≤ 2)/(h : @LE.le Nat ⟨fun a b => a < b⟩ (cost m) 2)/; s/by simp .bound, top.; omega/Nat.lt_trans h (by decide)/'
listed Good 's/odd : n % 2 = 1/odd : @HMod.hMod Nat Nat Nat ⟨fun a b => a - b⟩ n 2 = 1/'
# The printed statement shows what a name, a binder or an operator means.
printed() { cp $f keep; sed -i "$2" $f; tools/claims.py report out >/dev/null && grep -qF "$1" out/statements.md || refuse "not printed: $1"; cp keep $f; }
printed 'Sylvanite.Claim.cost m ≤ (2 : ℕ) →' ''
printed 'Sylvanite.Claim.B.length b' 's/^-- here/abbrev B := List Nat\ndef B.length (_ : B) := 0/; s/(m : Move)/(b : B) (_ : b.length = 0) &/'
printed 'Sylvanite.Claim.Function.Bijective' 's/^-- here/def Function.Bijective (_ : Nat) := True/; s/(m : Move)/(_ : Function.Bijective 1) &/'
printed '[i : Subsingleton Bool]' 's/^theorem main/variable [i : Subsingleton Bool] in include i in\n&/'
printed '@LE.le ℕ Sylvanite.Claim.' 's/^theorem main/local instance : LE Nat := ⟨fun _ _ => False⟩\n&/; s/by simp .bound, top.; omega/h.elim/'
printed '@LE.le ℕ { le :=' 's/(h : cost m ≤ 2)/(h : @LE.le Nat ⟨fun a b => a < b⟩ (cost m) 2)/; s/by simp .bound, top.; omega/Nat.lt_trans h (by decide)/'
printed '@HAdd.hAdd ℕ ℕ ℕ (@instHAdd ℕ Sylvanite.Claim.' 's/^theorem main/local instance : Add Nat := ⟨Nat.mul⟩\n&/; s/(m : Move)/(_o : 1 + 1 = 1) &/; s/by simp .bound/by clear _o; simp [bound/'
if [ "${1:-}" = kernels ]; then
  check; export PIECES=3 PASSED=$w/passed  # what has passed on the good export does not count for others
  tools/kernels.sh >/dev/null || refuse "the kernels refuse a good export"
  # The theorem main keeps its statement and gets the proof of the theorem before it; or becomes an axiom.
  python3 - <<'EOF'
import json
rows = [json.loads(l) for l in open("target/kernels/all.ndjson")]
main = next(r["in"] for r in rows if r.get("str", {}).get("str") == "main")
thms = [r for r in rows if "thm" in r]
a, b = next((x, y) for x, y in zip(thms, thms[1:]) if y["thm"]["name"] == main)
put = lambda f: open(f, "w").write("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows))
b["thm"]["value"] = a["thm"]["value"]
put("wrong.ndjson")
# It proves itself.
n = sum("ie" in r for r in rows)
rows.append({"const": {"name": b["thm"]["name"], "us": []}, "ie": n})
rows.append(rows.pop(rows.index(b)))
b["thm"]["value"] = n
put("cycle.ndjson")
t = b.pop("thm")
b["axiom"] = {"name": t["name"], "levelParams": t["levelParams"], "type": t["type"], "isUnsafe": False}
put("axiom.ndjson")
# A pinned constant with another type.
rows = [json.loads(l) for l in open("target/kernels/all.ndjson")]
a, b = [r["axiom"] for r in rows if "axiom" in r][:2]
a["type"] = 0
put("restated.ndjson")
EOF
  tools/claims.py export $w/wrong.ndjson >/dev/null || refuse "the planted export changes a statement"
  # by FILE KERNEL...: each of these kernels refuses the file itself.
  by() { local k; for k in "${@:2}"; do grep -q "^$k refuses" <<< "$(tools/kernels.sh on $1.ndjson $k 2>&1)" || refuse "$k accepts $1"; done; echo $1 >> ${PLANTS:-/dev/null}; }
  by wrong con-leche con-ron lean paranoid lean4lean nanoda; by cycle con-leche con-ron lean paranoid lean4lean
  by axiom con-leche con-ron
  ! target/kernels/cut 3 $w < cycle.ndjson >/dev/null 2>&1 || refuse "pieces.rs accepts a cycle"
  ! tools/claims.py export $w/axiom.ndjson >/dev/null 2>&1 || refuse "claims.py accepts an axiom"
  ! tools/claims.py export $w/restated.ndjson >/dev/null 2>&1 || refuse "claims.py accepts a changed pin"
fi
cd /; rm -rf "$w"; echo "pins: selftest OK"
