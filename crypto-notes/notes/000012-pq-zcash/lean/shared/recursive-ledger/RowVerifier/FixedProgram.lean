import RowVerifier.FixedRowKeys
import RowVerifier.CheckerSound
import RowVerifier.FieldConstants
/-! The fixed program is the relation; its fixed numbers pass. -/
namespace CompiledCircuits.BlakeRowVerifier
open LedgerRules.ChainCircuits TowerProofs.SlotPrograms
set_option maxRecDepth 100000
theorem pin_ok : pin.ok = true := by decide +kernel
/-- any program that passes the check -/
theorem rel {P : TowerProofs.SlotPrograms.Prog} {n net chw y u} {d : Leaf.Dg} (h : P.checkB n (tagCv net chw 201) (tagCv net chw 202) = true) (e : ∀ i < 4, u i = d.l.getD i 0) (H : P.Holds y u) :
    decW d = hashT net chw 202 [lane y 32 n, hashT net chw 201 [lane y 0 n, lane y 0 (n + 8)]] := by
  rw [hashT_short _ _ (by simp) (by simp), hashT_short _ _ (by simp) (by simp)]; exact Prog.checkB_sound h e H
/-- eb_ck: a premise, a closed test -/
theorem eb_rel (eb_ck : eb64.checkB 332 (tagCv 1 chid 201) (tagCv 1 chid 202) = true) {y u} {d : Leaf.Dg} (e : ∀ i < 4, u i = d.l.getD i 0) (H : pin.P.Holds y u) : ∃ al a b, decW d = hashT 1 chid 202 [al, hashT 1 chid 201 [a, b]] := ⟨_, _, _, rel eb_ck e H⟩
#print axioms eb_rel
#print axioms pin_ok
end CompiledCircuits.BlakeRowVerifier
