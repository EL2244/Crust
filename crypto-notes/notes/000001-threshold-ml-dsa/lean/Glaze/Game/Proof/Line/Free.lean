import Glaze.Game.Proof.Line.Cos
/-! # A score that reads no key -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open Cost.Leak (expNeg squared)
open scoped ENNReal
namespace Cos

/-- The centre of the score, at 640 places. -/
theorem centre_near {B r u : ℝ} {b q : ℤ} (B0 : 0 ≤ B) (B1 : B ≤ 1) (hb : |b / 2 ^ 640 - r| ≤ 2⁻¹ ^ 640) (hr : |r| ≤ 64)
    (hq : |q / 2 ^ 640 - u| ≤ 2 / 2 ^ 640) (hu : |u| ≤ 1) : |-(r * B * u) - B ^ 2 / 2| ≤ 2 ^ 10 ∧
    |((-(b * fix 640 B * q / 2 ^ 1280) - fix 640 (B ^ 2 / 2) : ℤ) : ℝ) / 2 ^ 640 - (-(r * B * u) - B ^ 2 / 2)| ≤ 2⁻¹ ^ 560 := by
  have p : |r * B * u| ≤ 64 := by
    rw [abs_mul, abs_mul, abs_of_nonneg B0]
    exact (mul_le_of_le_one_right (by positivity) hu).trans ((mul_le_of_le_one_right (abs_nonneg r) B1).trans hr)
  refine ⟨by rw [abs_le] at p ⊢; constructor <;> nlinarith [p.1, p.2], le_trans (b := 300 * 2⁻¹ ^ 640) ?_ (by norm_num)⟩
  have f := fix_near 640 B
  have f' := fix_near 640 (B ^ 2 / 2)
  obtain ⟨l, h⟩ := quot_near (b * fix 640 B * q) (d := 2 ^ 1280) (by positivity)
  rw [Int.cast_pow, Int.cast_ofNat, show (2 : ℝ) ^ 1280 = 2 ^ 640 * 2 ^ 640 by rw [← pow_add], Int.cast_mul, Int.cast_mul] at l h
  rw [Int.cast_sub, Int.cast_neg]
  generalize ((b * fix 640 B * q / 2 ^ 1280 : ℤ) : ℝ) = w at *
  generalize (fix 640 B : ℝ) = x at *
  generalize (fix 640 (B ^ 2 / 2) : ℝ) = y at *
  have s1 : ((2 : ℝ) ^ 640)⁻¹ ≤ 1 / 2 := by norm_num
  have s0 : 0 < ((2 : ℝ) ^ 640)⁻¹ := by positivity
  simp only [div_eq_mul_inv _ ((2 : ℝ) ^ 640), div_eq_mul_inv _ ((2 : ℝ) ^ 640 * 2 ^ 640), mul_inv, inv_pow] at hb hq f f' l h ⊢
  generalize ((2 : ℝ) ^ 640)⁻¹ = s at *
  have l' := mul_le_mul_of_nonneg_right l s0.le
  have h' := mul_le_mul_of_nonneg_right h.le s0.le
  have e : (b : ℝ) * x * q * (s * s) * s - r * B * u = (b * s - r) * (x * s) * (q * s) + r * (x * s - B) * (q * s) + r * B * (q * s - u) := by ring
  have x2 : |x * s| ≤ 2 := by rw [abs_le] at f ⊢; constructor <;> linarith [f.1, f.2]
  have q2 : |q * s| ≤ 2 := by rw [abs_le] at hq hu ⊢; constructor <;> linarith [hq.1, hq.2, hu.1, hu.2]
  have t1 : |(b * s - r) * (x * s) * (q * s)| ≤ s * 2 * 2 := by rw [abs_mul, abs_mul]; gcongr
  have t2 : |r * (x * s - B) * (q * s)| ≤ 64 * s * 2 := by rw [abs_mul, abs_mul]; gcongr
  have t3 : |r * B * (q * s - u)| ≤ 64 * 1 * (2 * s) := by rw [abs_mul, abs_mul, abs_of_nonneg B0]; gcongr
  rw [abs_le] at t1 t2 t3 f' ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, f'.1, f'.2]
end Cos

theorem freeNear (hr : RadiusNear) (hc : CosNear) (hd : DitherNear) : FreeNear := fun ρ row far => by
  obtain ⟨B0, B1⟩ := (Prem.rowFacts row).B
  have r := hr far
  have : IsProbabilityMeasure (if far then (chiLaw 257)[|(Set.Ico (endAt 0) (endAt 63))ᶜ] else chiLaw 257) := by
    split_ifs
    · exact cond_isProbabilityMeasure (by rw [Scores.chi_beyond]; simp)
    · infer_instance
  generalize (if far then (chiLaw 257)[|(Set.Ico (endAt 0) (endAt 63))ᶜ] else chiLaw 257) = ν at *
  have := projLaw_prob 256 1
  have : IsProbabilityMeasure (sphereLaw (256 + 1)) := sphereLaw_prob (by norm_num)
  let k (y : ℝ × ℝ) : PMF (ℤ × Bool) := (·, decide (y.1 ∉ Set.Ico (endAt 0) (endAt 63))) <$> dithered (-(y.1 * ρ.B * y.2) - ρ.B ^ 2 / 2)
  have mk (c : ℤ × Bool) : Measurable (k · c) := by
    have S : MeasurableSet (Prem.radii c.2) := by
      cases c.2
      · exact Prem.radii_false ▸ measurableSet_Ico
      · exact Prem.radii_true ▸ measurableSet_Ico.compl
    have : (k · c) = (Prod.fst ⁻¹' Prem.radii c.2).indicator fun y : ℝ × ℝ => dithered (-(y.1 * ρ.B * y.2) - ρ.B ^ 2 / 2) c.1 := funext fun y => by
      rw [Prem.map_pair_apply, Set.indicator_apply]
      simp only [Prem.radii, Set.mem_preimage, Set.mem_setOf_eq]
      split_ifs with m
      · rw [ind_pos m, one_mul]
      · rw [ind_neg m, zero_mul]
    rw [this]
    exact ((Prem.measurable_dither _).comp (by fun_prop)).indicator (measurable_fst S)
  have law : freeScore ρ ν = mix (ν.prod (projLaw 256 1)) k := by
    rw [projLaw, ← Measure.map_id (μ := ν), Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
      ← JointTest.Proof.mix_map _ (by fun_prop) mk]
    simp only [freeScore, k, Prod.map_fst, Prod.map_snd, id, one_mul]
  have main := (r.prod hc).mix mk (η := 2⁻¹ ^ 250) (k' := fun b => (·, decide (Beyond b.1)) <$>
      ditherBy (-(b.1 * fix 640 ρ.B * short b.2 / 2 ^ 1280) - fix 640 (ρ.B ^ 2 / 2))) fun b y h => by
    obtain ⟨⟨a, a', e⟩, w, u⟩ := h
    have c := Cos.centre_near (B := ρ.B) (by linarith) (by linarith) a a' (Cos.short_near w) u
    simp only [k, e]
    exact (excess_map _ _ _).trans (hd _ _ c.1 c.2)
  rw [law]
  refine le_trans (le_of_eq (congrArg _ ?_)) (main.trans ?_)
  · simp only [freeBy, PMF.bind_bind, PMF.bind_map]; rfl
  · simp only [Cos.halves]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end Glaze.Game.Line
