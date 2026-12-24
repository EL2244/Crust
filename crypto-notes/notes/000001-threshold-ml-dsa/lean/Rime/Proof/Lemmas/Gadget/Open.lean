import Mathlib

open Finset
open scoped ENNReal Classical

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.GadgetBinding

section abstract
variable {Ω X U D : Type*} [AddCommGroup X] [Fintype U] [Nonempty U]
variable (P : PMF Ω) (φ : Ω → X) (Gad : U → X) (Round : X → D)

noncomputable def openW (d : D) (ru : Ω × U) : ℝ≥0∞ :=
  if Round (φ ru.1 - Gad ru.2) = d then P ru.1 else 0

noncomputable def mass (d : D) (u : U) : ℝ≥0∞ := ∑' r, openW P φ Gad Round d (r, u)

section smooth
variable [Fintype X]

noncomputable def cellLaw (Round : X → D) : PMF D := (PMF.uniformOfFintype X).map Round

theorem cellLaw_apply (d : D) :
    cellLaw Round d = (#{y | Round y = d} : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  rw [cellLaw, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, @eq_comm _ d]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem mass_eq_sum (d : D) (u : U) :
    mass P φ Gad Round d u = ∑ x ∈ {x | Round (x - Gad u) = d}, P.map φ x := by
  rw [sum_filter, ← tsum_fintype (L := SummationFilter.unconditional X)]
  have : ∀ x, (if Round (x - Gad u) = d then P.map φ x else 0)
      = ∑' r, if Round (x - Gad u) = d ∧ x = φ r then P r else 0 := by
    intro x
    by_cases hx : Round (x - Gad u) = d
    · simp only [hx, if_true, true_and, PMF.map_apply]
    · simp [hx]
  rw [tsum_congr this, ENNReal.tsum_comm, mass]
  refine tsum_congr fun r => ?_
  rw [tsum_eq_single (φ r)]
  · simp [openW]
  · intro x hx; simp [hx]

def Smooth (ε : ℝ≥0∞) : Prop :=
  ∀ x, (1 - ε) * (Fintype.card X : ℝ≥0∞)⁻¹ ≤ P.map φ x ∧
    P.map φ x ≤ (1 + ε) * (Fintype.card X : ℝ≥0∞)⁻¹

end smooth

end abstract

section general

theorem tsum_pi_prod {α : Type*} (ι : Type*) [Fintype ι] (w : ι → α → ℝ≥0∞) :
    ∑' f : ι → α, ∏ i, w i (f i) = ∏ i, ∑' a, w i a := by
  revert w
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ w : ι → α → ℝ≥0∞, ∑' f : ι → α, ∏ i, w i (f i) = ∏ i, ∑' a, w i a) ?_ ?_ ?_ ι
  · intro ι κ _ e ih w
    let _ : Fintype ι := Fintype.ofEquiv κ e.symm
    rw [← (e.arrowCongr (Equiv.refl α)).tsum_eq, ← e.prod_comp, ← ih fun i => w (e i)]
    refine tsum_congr fun f => ?_
    rw [← e.prod_comp]
    simp
  · intro w; simp
  · intro ι _ ih w
    rw [← (Equiv.piOptionEquivProd (β := fun _ => α)).symm.tsum_eq, ENNReal.tsum_prod',
      Fintype.prod_option, ← ih, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun f => ?_
    rw [Fintype.prod_option]
    rfl

noncomputable def piPMF {ι α : Type*} [Fintype ι] (p : ι → PMF α) : PMF (ι → α) :=
  ⟨fun f => ∏ i, p i (f i), ENNReal.summable.hasSum_iff.2 (by rw [tsum_pi_prod]; simp)⟩

theorem piPMF_apply {ι α : Type*} [Fintype ι] (p : ι → PMF α) (f : ι → α) :
    piPMF p f = ∏ i, p i (f i) := rfl

noncomputable def prodPMF {α β : Type*} (p : PMF α) (p' : PMF β) : PMF (α × β) :=
  p.bind fun a => p'.map (Prod.mk a)

theorem prodPMF_apply {α β : Type*} (p : PMF α) (p' : PMF β) (a : α) (b : β) :
    prodPMF p p' (a, b) = p a * p' b := by
  rw [prodPMF, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro c hc; simp [Ne.symm hc]
  · intro a' ha; simp [PMF.map_apply, Ne.symm ha]

end general

end Rime.Lemmas.GadgetBinding
