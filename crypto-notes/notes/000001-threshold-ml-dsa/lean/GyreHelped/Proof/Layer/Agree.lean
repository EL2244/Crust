import Mathlib
/-! # Two pushforwards that agree off a set

If two maps of one distribution agree at every draw where either of them lands outside a set, the two pushforwards give each
point outside the set the same mass. This is the form of "identical until bad" for one step. -/
noncomputable section
namespace GyreHelped.Layer
open scoped ENNReal

theorem map_apply_eq_of_agree {α β : Type} (μ : PMF α) (F G : α → β) (B : β → Prop)
    (h : ∀ a, ¬ B (F a) ∨ ¬ B (G a) → F a = G a) (b : β) (hb : ¬ B b) : μ.map F b = μ.map G b := by
  rw [PMF.map_apply, PMF.map_apply]
  congr 1; funext a
  by_cases h1 : b = F a
  · have e := h a (Or.inl (h1 ▸ hb))
    rw [if_pos h1, if_pos (h1.trans e)]
  · by_cases h2 : b = G a
    · have e := h a (Or.inr (h2 ▸ hb))
      exact absurd (h2.trans e.symm) h1
    · rw [if_neg h1, if_neg h2]

end GyreHelped.Layer
