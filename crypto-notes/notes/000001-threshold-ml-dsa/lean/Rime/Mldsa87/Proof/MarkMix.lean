import Rime.Mldsa87.Proof.MarkPolySpec
noncomputable section
namespace Rime.Lemmas.OneRound.Mark
open Classical Finset Polynomial
open scoped ENNReal
namespace Mixing
variable {E Ω : Type} [Fintype E]

theorem eval_poly (v : (E → Bool) → ℝ) (z : ℂ) :
    (poly v).eval z = ∑ b, (v b : ℂ) * ∏ x, if b x then z else 1 - z := by
  simp only [poly, eval_finsetSum, eval_mul, eval_C, eval_prod]
  refine sum_congr rfl fun b _ => congrArg _ (prod_congr rfl fun x _ => ?_)
  split <;> simp
variable {a : Ω → ℝ≥0∞} {v : Ω → (E → Bool) → ℝ}
theorem weights (ha : ∑' w, a w ≤ 1) : Summable (fun w => (a w).toReal) ∧ ∑' w, (a w).toReal ≤ 1 := by
  have fin : ∑' w, a w ≠ ⊤ := (ha.trans_lt ENNReal.one_lt_top).ne
  refine ⟨ENNReal.summable_toReal fin, ?_⟩
  rw [← ENNReal.tsum_toReal_eq fun w => ((ENNReal.le_tsum w).trans_lt (ha.trans_lt ENNReal.one_lt_top)).ne]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ha)
omit [Fintype E] in
theorem parts (ha : ∑' w, a w ≤ 1) (hv : ∀ w b, v w b ∈ Set.Icc (0 : ℝ) 1) (b : E → Bool) :
    Summable fun w => (a w).toReal * v w b :=
  Summable.of_nonneg_of_le (fun w => mul_nonneg ENNReal.toReal_nonneg (hv w b).1)
    (fun w => mul_le_of_le_one_right ENNReal.toReal_nonneg (hv w b).2) (weights ha).1
theorem eval_mean (ha : ∑' w, a w ≤ 1) (hv : ∀ w b, v w b ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    (poly fun b => ∑' w, (a w).toReal * v w b).eval z = ∑' w, ((a w).toReal : ℂ) * (poly (v w)).eval z := by
  simp only [eval_poly, mul_sum]
  rw [Summable.tsum_finsetSum fun b _ => ?_]
  · refine sum_congr rfl fun b _ => ?_
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
    exact tsum_congr fun w => by push_cast; ring
  · simpa [mul_assoc] using (Complex.summable_ofReal.2 (parts ha hv b)).mul_right (∏ x, if b x then z else 1 - z)
end Mixing
open Rime.Lemmas.OneRound.Mark.Mixing in
theorem mixes : Mixes := by
  intro E Ω _ a v ha hv u
  refine ⟨fun c hc z => ?_, fun z => ?_, ?_⟩
  · have each (w : Ω) : ‖((a w).toReal : ℂ) * (poly (v w)).eval z‖ ≤ (a w).toReal * Real.exp (c * ‖z‖) := by
      by_cases h : a w = 0
      · simp [h]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hc w h z) ENNReal.toReal_nonneg
    have big := (weights ha).1.mul_right (Real.exp (c * ‖z‖))
    have small := Summable.of_nonneg_of_le (fun w => norm_nonneg _) each big
    rw [eval_mean ha hv]
    refine (norm_tsum_le_tsum_norm small).trans ((small.tsum_le_tsum each big).trans ?_)
    rw [tsum_mul_right]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (weights ha).2
  · simp only [rate, mul_sum, u]
    rw [Summable.tsum_finsetSum fun b _ => ?_]
    · refine sum_congr rfl fun b _ => ?_
      rw [← tsum_mul_right]
      exact tsum_congr fun w => mul_assoc ..
    · simpa [mul_assoc] using (parts ha hv b).mul_right (∏ x, if b x then z else 1 - z)
  · simp only [Mark.slope, mul_sum, mul_sub, u]
    rw [Summable.tsum_finsetSum fun x _ => (parts ha hv _).sub (parts ha hv _)]
    exact sum_congr rfl fun x _ => ((parts ha hv _).tsum_sub (parts ha hv _)).symm
end Rime.Lemmas.OneRound.Mark
