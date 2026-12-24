import Rime.Proof.Lemmas.Hints.Meas
/-! # Laws and densities for the lemmas on Gaussians -/

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Rime.Lemmas.Hybrids

/-- A coin that falls true with the probability min(p, 1). -/
noncomputable def coin (p : ℝ≥0∞) : PMF Bool :=
  PMF.ofFintype (fun b => if b then min p 1 else 1 - min p 1) (by
    simp [add_tsub_cancel_of_le (min_le_right p 1)])
noncomputable def wP {α : Type} [Inhabited α] (f : α → ℝ≥0∞) : PMF α :=
  if h : ∑' a, f a ≠ 0 ∧ ∑' a, f a ≠ ∞ then PMF.normalize f h.1 h.2 else PMF.pure default
noncomputable def cond {α : Type} [Inhabited α] (p : PMF α) (E : α → Prop) : PMF α :=
  wP fun a => if E a then p a else 0
noncomputable def SR {α : Type} (a : ℝ) (p q : PMF α) : ℝ≥0∞ := ∑' x, p x ^ a * q x ^ (1 - a)

section gauss
variable {κ : Type} [Fintype κ]
noncomputable def nsq (σ x : κ → ℝ) : ℝ := ∑ i, (x i / σ i) ^ 2
noncomputable def rho (σ x : κ → ℝ) : ℝ := Real.exp (-nsq σ x / 2)
noncomputable def DG (σ u : κ → ℝ) : PMF (κ → ℤ) :=
  wP fun z => ENNReal.ofReal (rho σ fun i => z i - u i)
noncomputable def Nd (σ x : κ → ℝ) : ℝ := (∏ i, (σ i * √(2 * Real.pi))⁻¹) * rho σ x
noncomputable def NdV (σ : κ → ℝ) (ω : ℝ) (v x : κ → ℝ) : ℝ :=
  (∏ i, (σ i * √(2 * Real.pi))⁻¹) / ω *
    Real.exp (-(nsq σ x + (1 / ω ^ 2 - 1) * (∑ i, x i * v i / σ i ^ 2) ^ 2 / nsq σ v) / 2)
end gauss

end Rime.Lemmas.Hybrids
