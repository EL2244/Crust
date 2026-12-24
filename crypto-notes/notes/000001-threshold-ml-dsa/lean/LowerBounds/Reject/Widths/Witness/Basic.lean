import LowerBounds.Reject.Widths.Main
/-! # Equal widths: an instance and a control

Two parties with inner half-widths 1 and 4 and no shift keep a quarter of the slab of half-width 1; equal widths 2,
their geometric mean, keep 7/16. With a negative shift the claim fails, so the condition `0 ≤ β` is needed. -/
noncomputable section
namespace LowerBounds.Reject.Widths
open MeasureTheory Set Finset

theorem realFactor_two (β r : ℝ) (x : Fin 2 → ℝ) (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1) (hr : 0 ≤ r)
    (ha : 0 ≤ pairArea (x 0) (x 1) r) :
    realFactor β x r = (2 * (x 0 + β))⁻¹ * (2 * (x 1 + β))⁻¹ * pairArea (x 0) (x 1) r := by
  rw [realFactor_eq, mass_two x h0 h1 hr, ENNReal.toReal_ofReal ha, Fin.prod_univ_two]

theorem geoMean_one_four : geoMean ![(1 : ℝ), 4] = 2 := by
  rw [geoMean, Fin.prod_univ_two]
  norm_num

/-- The instance: equal widths at the geometric mean pass strictly more often. -/
theorem instance_gain : realFactor 0 ![(1 : ℝ), 4] 1 = 1 / 4 ∧
    realFactor 0 (fun _ : Fin 2 => geoMean ![(1 : ℝ), 4]) 1 = 7 / 16 := by
  rw [geoMean_one_four]
  constructor
  · rw [realFactor_two _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num [pairArea, ramp])]
    norm_num [pairArea, ramp]
  · rw [realFactor_two _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num [pairArea, ramp])]
    norm_num [pairArea, ramp]

/-- The control: with a negative shift the mix of widths beats equal widths. -/
theorem control_negative_shift :
    ¬ realFactor (-9 / 10) ![(1 : ℝ), 4] 1 ≤ realFactor (-9 / 10) (fun _ : Fin 2 => geoMean ![(1 : ℝ), 4]) 1 := by
  rw [geoMean_one_four, realFactor_two _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num [pairArea, ramp]),
    realFactor_two _ _ (fun _ => 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num [pairArea, ramp])]
  norm_num [pairArea, ramp]

end LowerBounds.Reject.Widths
