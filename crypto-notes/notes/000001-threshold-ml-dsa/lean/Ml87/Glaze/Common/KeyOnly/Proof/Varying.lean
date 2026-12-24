import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
import Ml87.Glaze.Common.KeyOnly.Proof.Top
-- A copy of `Common.KeyOnly.Proof.Varying`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # Errors that depend on the key: proof -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
open scoped ENNReal
variable {key : PMF Key} {χ : PMF Pair} {good : Key → Prop} {κ c D y : ℝ}

theorem lift_real {p p₁ p₂ p₃ : P Prop} (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hD : 0 ≤ D) (h : ∀ g, fixed (V := fun _ => Out) g p True ≤
    .ofReal c * .ofReal κ * (fixed (V := fun _ => Out) g p₁ True + fixed (V := fun _ => Out) g p₂ True +
      fixed (V := fun _ => Out) g p₃ True) + (.ofReal D + key.toOuterMeasure {k | ¬ good k})) :
    Pr p ≤ c * (κ * (Pr p₁ + Pr p₂ + Pr p₃)) + D + (key.toOuterMeasure {k | ¬ good k}).toReal := by
  have h := Whole.lift (fun _ : Bytes => unif Out) _ _ _ _ _ _ h
  simp only [← Ladder.law_eq_lazy] at h
  have bad := ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one key {k | ¬ good k})
  have t1 := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) (ENNReal.ofReal_ne_top (r := κ)))
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨law_top p₁, law_top p₂⟩, law_top p₃⟩)
  have t2 := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top (r := D), bad⟩
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t1, t2⟩) h
  rw [ENNReal.toReal_add t1 t2, ENNReal.toReal_add ENNReal.ofReal_ne_top bad, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨law_top _, law_top _⟩) (law_top _), ENNReal.toReal_add (law_top _) (law_top _),
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hκ, ENNReal.toReal_ofReal hD] at h
  unfold Pr; linarith
theorem pr_false : Pr (pure False) = 0 := congrArg ENNReal.toReal ((pure_true False).trans (ind_neg not_false))
end Common.KeyOnly
