import LowDegreePcd.ChargingLemma
/-! Adaptive runs, and the number of points that a span determines. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle
variable {F Φ Y : Type*} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]

/-- An adaptive deterministic run: S j f = span of the functionals asked in steps 1..j. The queries of
step j+1 (any number of functionals at once) are a function of f|S j; total weight ≤ T. -/
structure Run (F Φ Y : Type*) [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y] where
  n : ℕ
  T : ℕ
  S : ℕ → (Φ →ₗ[F] Y) → Submodule F Φ
  S0 : ∀ f, S 0 f = ⊥
  mono : ∀ j f, S j f ≤ S (j+1) f
  meas : ∀ j f g, Agree (S j f) f g → S (j+1) g = S (j+1) f
  dim : ∀ f, Module.finrank F (S n f) ≤ T

namespace Run
variable (R : Run F Φ Y)
lemma mono' (f) {i j} (h : i ≤ j) : R.S i f ≤ R.S j f :=
  monotone_nat_of_le_succ (f := fun j => R.S j f) (fun j => R.mono j f) h
lemma meas0 (j f g) (h : Agree (R.S j f) f g) : R.S j g = R.S j f := by
  cases j with
  | zero => rw [R.S0, R.S0]
  | succ j => exact R.meas j f g (h.mono (R.mono j f))
end Run

variable {W : Type*}
lemma Sys.ne_zero {e : W → Φ} {K} (he : Sys F e K) (hK : 1 ≤ K) (w) : e w ≠ 0 := by
  intro h
  have := he (Finsupp.single w 1) ((card_le_card Finsupp.support_single_subset).trans (by simpa))
    (by simp [h])
  simp at this

variable [Module.Finite F Φ] [Fintype W]

/-- at most dim U points lie in U -/
theorem D_card {e : W → Φ} {K} (he : Sys F e K) (U : Submodule F Φ) (d : ℕ)
    (hU : Module.finrank F U ≤ d) (hK : d + 1 ≤ K) : (univ.filter fun w => e w ∈ U).card ≤ d := by
  refine disjoint_support_bound he U d 1 hU (by omega) _ (fun w => Finsupp.single w 1)
    (fun w _ => (card_le_card Finsupp.support_single_subset).trans (by simp))
    (fun w hw => by simpa using (mem_filter.1 hw).2) (fun w _ => by simp) ?_
  intro i _ j _ hne w hw
  have : i = w := by by_contra c; simp [c] at hw
  subst this; simp [hne]

end LowDegreeOracle
#print axioms LowDegreeOracle.D_card
