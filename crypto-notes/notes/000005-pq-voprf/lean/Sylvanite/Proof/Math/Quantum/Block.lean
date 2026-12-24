import Sylvanite.Proof.Math.Quantum.Rt
import Sylvanite.Proof.Math.Oracle.Eager
import Sylvanite.Spec.Lemmas.Math.Quantum.Block
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Block
/-! The block structure of a query to the compressed oracle. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {L L' : Log Q R} {q : Query R M}

theorem wsq_cquery {m : Bas R M → ℝ≥0∞}
    (hw : ∀ w w' db, q.at' w = q.at' w' → m (w, db) = m (w', db))
    (hm : ∀ b x o, target L q b.1 = some x → m (put b x o) = m b) (ψ : Vec (Bas R M)) :
    wsq m (cquery L q ψ) = wsq m ψ := by
  rw [cquery_eq, wsq_swapAt hm, wsq_ctrl hw, wsq_swapAt hm]

theorem swapAt_swapAt (ψ : Vec (Bas R M)) : swapAt L q (swapAt L q ψ) = ψ := by
  funext b
  cases h : target L q b.1 with
  | none => rw [swapAt_of_none h, swapAt_of_none h]
  | some x =>
    rw [swapAt_of_some h, swap_congr (φ := swap x ψ) fun o => swapAt_of_some (b := put b x o) h ψ,
      swap_swap]

theorem cquery_proj {p : Bas R M → Prop}
    (hp : ∀ b b' : Bas R M, q.at' b'.1 = q.at' b.1 →
      (∀ y, target L q b.1 ≠ some y → b'.2 y = b.2 y) → (p b' ↔ p b)) (ψ : Vec (Bas R M)) :
    cquery L q (proj p ψ) = proj p (cquery L q ψ) := by
  classical
  funext b
  rw [proj_apply]
  split_ifs with h
  · exact cquery_congr fun b' h₁ h₂ => by rw [proj_apply, if_pos ((hp b b' h₁ h₂).2 h)]
  · rw [cquery_congr (φ := 0) fun b' h₁ h₂ => by
      rw [proj_apply, if_neg fun h' => h ((hp b b' h₁ h₂).1 h')]; rfl, map_zero]; rfl

end Sylvanite.Quantum
