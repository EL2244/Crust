import LowerBounds.Reject.Masked.Rows.Witness.Table
import LowerBounds.Reject.Masked.Counts.Witness.Favoured
/-! # The control for the length of the coalitions' vectors -/
noncomputable section
namespace LowerBounds.Reject.Masked.Rows.Witness
open MeasureTheory Finset
open LowerBounds.Reject.Masked.Counts LowerBounds.Reject.Masked.Witness

/-- **Control: the vectors `ψ_J` must have length at most 1.** With longer vectors a test meets all other premises of
`AnyRows` at every set, and always passes. -/
theorem control_long (T N : ℕ) (h1 : 1 ≤ T) (h2 : T ≤ 25) (D : Type) [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (a : Fin 1 → ℝ) (ψ : Sets N (T - 1) → Fin 1 → ℝ) (P : Model T 11 256 1 D),
      (∀ J, a ⬝ᵥ ψ J = 1) ∧ ∀ S, Signs a ψ 6.3 1.41 S P ∧ P.pass = 1 := by
  have h := Even.idle_ok (T := T) data hm hc (fun _ : Fin 1 => (1 : ℝ) / 2 ^ 50) 6.3 1.41
  have hS : Model.Ok (T := T) { Even.idle T data c (fun _ : Fin 1 => (1 : ℝ) / 2 ^ 50) 6.3 1.41 with acc := fun _ _ _ => 1 } 49 :=
    ⟨h.1, h.2.1, measurable_const, fun _ _ _ => le_rfl, h.2.2.2.2⟩
  refine ⟨fun _ => 1 / 2 ^ 50, fun _ _ => 2 ^ 50, _, fun _ => by simp [dotProduct], fun S =>
    ⟨⟨hS, rfl, rfl, fun _ => rfl, always_keyFree hS (fun _ _ _ => rfl) (Even.miss_nonempty h1 S) _ ?_⟩, pass_one hS fun _ _ _ => rfl⟩⟩
  have e := Favoured.base_idle (T := T) data c (fun _ : Fin 1 => (1 : ℝ) / 2 ^ 50) 6.3 1.41
  change _ * _ * _ * _ * (Even.idle T data c (fun _ : Fin 1 => (1 : ℝ) / 2 ^ 50) 6.3 1.41).base 49 / 2 ≤ _
  rw [e]
  have hT : (T : ℝ) ≤ 25 := by exact_mod_cast h2
  simp only [Even.idle, dotProduct, Finset.univ_unique, Finset.sum_singleton]
  push_cast
  nlinarith

end LowerBounds.Reject.Masked.Rows.Witness
