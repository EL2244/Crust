import Rime.Proof.Lemmas.Hybrids.Defs

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Rime.Lemmas.Hybrids

set_option linter.unusedSectionVars false
section base
variable {α : Type} [Inhabited α]

theorem wP_apply {f : α → ℝ≥0∞} (h0 : ∑' a, f a ≠ 0) (ht : ∑' a, f a ≠ ∞) (a : α) :
    wP f a = f a * (∑' a, f a)⁻¹ := by
  unfold wP; rw [dif_pos ⟨h0, ht⟩, PMF.normalize_apply]

end base

section gauss
variable {κ : Type} [Fintype κ]

noncomputable def Cn (σ : κ → ℝ) : ℝ := ∏ i, (σ i * √(2 * Real.pi))⁻¹

theorem Cn_pos {σ : κ → ℝ} (hσ : ∀ i, 0 < σ i) : 0 < Cn σ :=
  Finset.prod_pos fun i _ => inv_pos.2 (mul_pos (hσ i) (Real.sqrt_pos.2 (by positivity)))

theorem Nd_eq (σ x : κ → ℝ) : Nd σ x = Cn σ * rho σ x := rfl

end gauss

end Rime.Lemmas.Hybrids
