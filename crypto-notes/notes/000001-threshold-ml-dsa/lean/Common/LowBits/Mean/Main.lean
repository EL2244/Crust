import Common.LowBits.Mean.Proof.Top
import Common.LowBits.Main
/-! # The share of atypical keys in the mean: the theorems -/
namespace Common.LowBits.Mean
open MeasureTheory

theorem small : Small := fun pre _ lo hi => small_of pre lo hi mostKeysLight ballMoment ballZero LowBits.Main.signs
theorem closes : Closes := closes_of small
theorem outer : Outer := fun pre L n _ G c lo hi hc mG h =>
  ⟨fun H => G H + n * share pre L H + c, (mG.add ((small pre L lo hi).1.const_mul _)).add_const _, h,
    closes pre L n _ G c lo hi hc fun _ => le_rfl⟩
theorem signed : Signed := fun pre L n f g c lo hi h i j => by
  obtain ⟨m, b⟩ := small pre L lo hi
  have h0 (H) : 0 ≤ share pre L H := Finset.expect_nonneg fun _ _ => ENNReal.toReal_nonneg
  have s : Integrable (share pre L) tables :=
    ⟨m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall h0)).2 (b.trans_lt ENNReal.ofReal_lt_top)⟩
  have b' : ∫ H, share pre L H ∂tables ≤ 1 / 2 ^ 203 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) m.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) b
  have t : Integrable (fun H => g H + n * share pre L H) tables := j.add (s.const_mul _)
  refine (integral_mono i (t.add (integrable_const c)) h).trans ?_
  rw [integral_add' t (integrable_const c), integral_add j (s.const_mul _), integral_const_mul]
  have := mul_le_mul_of_nonneg_left b' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [mul_one_div] at this
  linarith
end Common.LowBits.Mean
