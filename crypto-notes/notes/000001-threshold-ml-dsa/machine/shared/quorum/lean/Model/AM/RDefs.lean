import Model.AM.RStmt
import Model.AM.RField
namespace E2E.AD.MR
open Lean.Grind MM Fields Classical E2E.PR
set_option linter.unusedSectionVars false
attribute [local irreducible] Par.Form Par.test Par.send Par.out XP' XQ' Par.step view

/-- ℓ − ℓ' on the old side and on the new side. One of the two is 0. -/
def mOld {F : Type} [Field F] (pt : Id → F) (R : Par) (i : Id) (x : F) : F := ell pt R.cOld x - ell pt (R.addC i).cOld x
def mNew {F : Type} [Field F] (pt : Id → F) (R : Par) (i : Id) (x : F) : F := ell pt R.cNew x - ell pt (R.addC i).cNew x
/-- The list of the coin, as the first place holds it that has read it. -/
def coinC (T : RunSt) : Common :=
  match (List.finRange 256).find? fun j => decide (4 ≤ (T.tr j).length) with
  | some j => ((T.tr j).getD 3 .nil).com
  | none => .nil

variable {R : Par} {i : Id}
theorem addC_of {c : Id} (h : R.C c = true) : (R.addC i).C c = true := by
  show upd R.C i true c = true
  unfold upd; split
  · rfl
  · exact h
variable (hR : R.Ok) (hR' : (R.addC i).Ok) (hk : R.kind = .reshare)
include hR hR' hk
theorem dir {F : Type} [Field F] {pt : Id → F} (hz : ∀ c, pt c ≠ 0) : Dir R pt (mOld pt R i) (mNew pt R i) where
  po := ((ell_isPoly pt R.cOld).mono (Nat.succ_le_succ hR.S_cor)).sub ((ell_isPoly pt _).mono (Nat.succ_le_succ hR'.S_cor))
  zo := by unfold mOld mNew; simp only [ell_zero fun c _ => hz c]
  co c hc := by
    unfold mOld; rw [ell_pt pt hc, ell_pt pt (mem_cOld.2 ⟨(mem_cOld.1 hc).1, addC_of (mem_cOld.1 hc).2⟩)]; grind
  pn := ((ell_isPoly pt R.cNew).mono (Nat.succ_le_succ (hR.N_ok hk).2.2.2.2)).sub
    ((ell_isPoly pt _).mono (Nat.succ_le_succ (hR'.N_ok hk).2.2.2.2))
  cn c hc := by
    unfold mNew; rw [ell_pt pt hc, ell_pt pt (mem_cNew.2 ⟨(mem_cNew.1 hc).1, addC_of (mem_cNew.1 hc).2⟩)]; grind

omit hR' in
theorem coin_at {ω : Om} {T U : RunSt} (hU : Inv R ω U) (e : U.tr = T.tr) {j : Id} {l rest : List Reply}
    (hl : T.tr j = l ++ rest) (h : l.length = 4) :
    R.coinP' (l.getD 3 .nil).com = R.coinP' (coinC T) ∧ R.coinQ' (l.getD 3 .nil).com = R.coinQ' (coinC T) := by
  have h4 : 4 ≤ (T.tr j).length := by rw [hl, List.length_append]; omega
  have e3 : l.getD 3 .nil = (T.tr j).getD 3 .nil := by
    rw [hl, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  rw [e3]
  unfold coinC
  split
  · rename_i k hk'
    have := List.find?_some hk'
    have a := coin_agree hR hk hU (i := j) (i' := k) (e ▸ h4) (e ▸ of_decide_eq_true this)
    rw [e] at a; exact a
  · rename_i hn
    exact absurd (decide_eq_true h4) (List.find?_eq_none.1 hn j (List.mem_finRange j))

omit hR hR' in
theorem big_join {ω : Om} {u : RunSt} (hI : Inv R ω u) (x : RunIn) {j : Id} (h : 2 ≤ ((R.step ω u x).2.tr j).length) :
    (R.step ω u x).2.join = u.join := by
  have hI' := step_inv hk hI x
  have c := step_case (ω := ω) hk u x
  generalize R.step ω u x = r at c h hI'
  cases c with
  | idle => rfl
  | drop => rfl
  | peek => rfl
  | join i J h1 h2 =>
    have := after_dealt hk hI' h (mem_hon.2 ⟨h1, h2⟩)
    rw [emit_tr, PR.upd_self] at this; cases this
  | acc => exact emit_join _ _ _ _

end E2E.AD.MR
