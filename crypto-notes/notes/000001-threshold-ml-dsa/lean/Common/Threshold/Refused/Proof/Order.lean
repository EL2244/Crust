import Common.Threshold.Refused.Proof.Staged
/-! # The order of chances passes through hosts -/
noncomputable section
namespace Common.Threshold.Refused
open Classical Function
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {p q : Prog Q R Prop}
theorem le_via (r : (x : Q) → Prog Q' R' (R x)) (h : p.Le q) : (p.via r).Le (q.via r) := fun τ g t => by
  rw [lawWith_via, lawWith_via]; exact h _ _ _
theorem le_serve (r : (x : Q) → σ → Prog Q' R' (R x × σ)) (h : p.Le q) (s) :
    (Prod.fst <$> p.serve r s).Le (Prod.fst <$> q.serve r s) := fun τ g t => by
  rw [lawWith_map, lawWith_map, lawWith_serve, lawWith_serve]
  simp only [PMF.toOuterMeasure_map_apply]
  exact h _ _ _
theorem le_and (P : Prop) (h : p.Le q) : ((P ∧ ·) <$> p).Le ((P ∧ ·) <$> q) := fun τ g t => by
  rw [lawWith_map, lawWith_map]
  simp only [PMF.toOuterMeasure_map_apply]
  by_cases c : P
  · simpa [Set.preimage, c] using h τ g t
  · simp [Set.preimage, c]
end Common.Threshold.Refused
