import LowerBounds.Reject.Rests.Witness.Sixty
import LowerBounds.Reject.Masked.Counts.Witness.Controls
/-! # The count needs a hard pair -/
noncomputable section
namespace LowerBounds.Reject.Rests.Witness
open MeasureTheory
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Witness LowerBounds.Reject.Masked.Counts

/-- **Control: the deviations must be hard.** With small deviations, the test that always passes meets all other premises of
`Sixty` at every set. -/
theorem control_narrow (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) (k : Sets 25 17 → Kind) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (ρ : ℝ) (P : Model 17 11 256 M D)
      (v : Sets 25 17 → Fin 17 → Fin M → ℝ), Sharing a ψ ∧ 0 < ρ ∧
      ∀ S, (Signs a ψ ρ ρ S P ∧ Held ψ S (v S) ∧ factor (v S) ≤ 2 ^ 40 ∧ Reads P (v S) (k S)) ∧ P.pass = 1 := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (fun _ : Fin (Fintype.card (Sets 25 (17 - 1))) => (1 : ℝ)) ⬝ᵥ (fun _ => 1) *
    (Fintype.card (Sets 25 (17 - 1)) : ℕ) := ⟨_, rfl⟩
  have h0 : 0 ≤ x := hx ▸ mul_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  have h := Controls.always_signs data hm hc (a := fun _ => 1) (Even.unit 25 17) (ρ₁ := 1 / (2 ^ 32 * (x + 1)))
    (ρ₂ := 1 / (2 ^ 32 * (x + 1))) (by
      rw [← hx]
      have h1 : x * (1 / (2 ^ 32 * (x + 1))) ^ 2 ≤ 1 / 2 ^ 64 := by
        rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg x]
      generalize (1 / (2 ^ 32 * (x + 1)) : ℝ) ^ 2 = y at h1 ⊢
      nlinarith)
  exact ⟨_, _, _, _, _, split, Even.sharing_unit, by positivity, fun S => ⟨⟨(h S).1, split_held S, split_factor S,
    reads_blind (c := c) (fun _ => rfl) (fun _ _ _ _ => rfl) _ _⟩, (h S).2⟩⟩

end LowerBounds.Reject.Rests.Witness
