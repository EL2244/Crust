import Rime.Proof.Lemmas.Hybrids.GPBase

open scoped ENNReal BigOperators Classical
open MeasureTheory

namespace Rime.Lemmas.Hybrids.GP

set_option linter.unusedSectionVars false

variable {κ G ι : Type} [Fintype κ] [AddCommGroup G] [Fintype G] (Ab : (κ → ℤ) →+ G)
  (σ : κ → ℝ) (ε : ℝ) (U : ℝ≥0∞)

def SmA : Prop := ∀ (σ' u : κ → ℝ) w, (∀ j, σ j ≤ √2 * σ' j) →
  ∑' z : κ → ℤ, (if Ab z = w then Nw σ' u z else 0) ∈
    Set.Icc (ENNReal.ofReal (1 - ε) * U) (ENNReal.ofReal (1 + ε) * U)

noncomputable def cosum (σ' u : κ → ℝ) (w : G) : ℝ≥0∞ := ∑' z : κ → ℤ, if Ab z = w then Nw σ' u z else 0

variable {Ab σ ε U}

theorem Nw_eq {σ' : κ → ℝ} (hσ : ∀ i, 0 < σ' i) (u : κ → ℝ) (z : κ → ℤ) :
    Nw σ' u z = ENNReal.ofReal (Cn σ') * ENNReal.ofReal (rho σ' fun j => (z j : ℝ) - u j) := by
  rw [Nw, Nd_eq, ENNReal.ofReal_mul (Cn_pos hσ).le]

theorem cosum_mem (hS : SmA Ab σ ε U) {σ' : κ → ℝ} (hle : ∀ j, σ j ≤ √2 * σ' j) (u : κ → ℝ) (w : G) :
    cosum Ab σ' u w ∈ Set.Icc (ENNReal.ofReal (1 - ε) * U) (ENNReal.ofReal (1 + ε) * U) := hS σ' u w hle

end Rime.Lemmas.Hybrids.GP
