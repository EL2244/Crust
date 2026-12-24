import Rime.Proof.Lemmas.Gaussian.HintEasyFlat
open Rime.Lemmas.GadgetBinding

open scoped ENNReal BigOperators Classical

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.GadgetBinding (openW mass cellLaw)

section
variable {Ω X U D : Type} [AddCommGroup X] [Fintype X] [Fintype U] [Nonempty U] (P : PMF Ω) (φ : Ω → X)
  (Gad : U → X) (Round : X → D)

theorem mass_shift (d : D) (u : U) :
    mass P φ Gad Round d u = ∑ y ∈ Finset.univ.filter (fun y => Round y = d), P.map φ (y + Gad u) := by
  rw [mass_eq_sum]
  refine Finset.sum_nbij' (fun x => x - Gad u) (fun y => y + Gad u) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simpa using hx
  · intro y hy; simpa using hy
  · intro x _; simp
  · intro y _; simp
  · intro x _; simp

variable {P φ}

theorem mass_cell {e : ℝ≥0∞} (hf : Flat P φ e) (d : D) (u : U) :
    mass P φ Gad Round d u ≤ e * cellLaw Round d ∧ cellLaw Round d ≤ e * mass P φ Gad Round d u := by
  rw [mass_shift, cellLaw_apply]
  have hc : ((Finset.univ.filter fun y => Round y = d).card : ℝ≥0∞) =
      (Finset.univ.filter fun y : X => Round y = d).card := rfl
  constructor
  · calc _ ≤ ∑ _y ∈ Finset.univ.filter (fun y => Round y = d), e * (Fintype.card X : ℝ≥0∞)⁻¹ :=
          Finset.sum_le_sum fun y _ => hf.le_div P φ _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · calc _ = ∑ _y ∈ Finset.univ.filter (fun y => Round y = d), (Fintype.card X : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Finset.univ.filter (fun y => Round y = d), e * P.map φ (y + Gad u) :=
          Finset.sum_le_sum fun y _ => hf.inv_le P φ _
      _ = _ := by rw [Finset.mul_sum]

end

end Rime.Lemmas.GaussianHints
