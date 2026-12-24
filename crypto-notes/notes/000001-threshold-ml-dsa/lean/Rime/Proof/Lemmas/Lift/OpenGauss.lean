import Mathlib
/-! # The tail of a normal law -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace Rime.Lemmas.LiftOpen

/-- The chance that a standard normal value lies above x. -/
noncomputable def Qf (x : ℝ) : ℝ := (gaussianReal 0 1).real (Ioi x)

theorem gaussianReal_eq_map_std (m : ℝ) (d : ℝ≥0) :
    gaussianReal m d = (gaussianReal 0 1).map fun x => √(d : ℝ) * x + m := by
  have : (fun x : ℝ => √(d : ℝ) * x + m) = (· + m) ∘ (√(d : ℝ) * ·) := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]
  congr 1
  · simp
  · ext; simp

theorem gaussianReal_real_Ioi {d : ℝ≥0} (hd : d ≠ 0) (m t : ℝ) :
    (gaussianReal m d).real (Ioi t) = Qf ((t - m) / √(d : ℝ)) := by
  have hp : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd))
  rw [gaussianReal_eq_map_std, Qf, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Ioi]
  congr 2
  ext x
  simp only [mem_preimage, mem_Ioi]
  rw [div_lt_iff₀ hp]
  constructor <;> intro h <;> linarith

end Rime.Lemmas.LiftOpen
