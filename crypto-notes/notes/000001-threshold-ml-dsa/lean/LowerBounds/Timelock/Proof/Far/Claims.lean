import LowerBounds.Timelock.Proof.Far.Row
import LowerBounds.Timelock.Proof.Far.Slope3
/-! The claims on far keys. -/
namespace LowerBounds.Timelock.Far
open Real Finset Filter
open scoped ENNReal

theorem lower_holds : ClaimLower := fun _ S ε D U r E hε hE hS =>
  le_trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith [offset_gt]) hε.le))
    (boundSharp S ε D U r E hε hE hS)

theorem slope_holds : ClaimSlope := by
  intro K S ε D U r E hε h1 hE hS h4 x
  refine le_trans ?_ (boundSlope S ε D U r E hε h1 hE hS h4)
  by_cases hx : 0 ≤ x - logb 2 x - 2.1
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (kstar_ge hε) hx)
  · have hc : 0 ≤ 1 / ε + 1 / 2 - log 2 / 8 * ε := by
      have := log_two_lt_d9
      have : 0 < 1 / ε := by positivity
      nlinarith
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (not_le.1 hx).le)]
    exact zero_le

theorem binary_holds : ClaimBinary := by
  intro ε D hε
  refine ⟨bin_req hε D, fun U m n hmn hm => (bin_upper ε D U n).trans (ENNReal.ofReal_le_ofReal ?_),
    fun U n => bin_upper ε D U n⟩
  rw [upper, ← sum_range_add_sum_Ico _ hmn]
  have a : ∑ j ∈ range m, (fl ε D U j : ℝ) / 2 ^ (j + 1) = 0 := sum_eq_zero fun j hj => by
    rw [fl, Int.toNat_eq_zero.2 (by have := hm j (mem_range.1 hj); omega)]; simp
  have b : ∑ j ∈ Ico m n, (fl ε D U j : ℝ) / 2 ^ (j + 1) ≤ (n - m) * (1 / ε + 1 / 2) := by
    have := sum_le_card_nsmul (Ico m n) _ _ fun j _ => level_le hε D U j
    rwa [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmn] at this
  have c : (fc ε D U : ℝ) ≤ (1 + ε) * D := by
    have h0 : 0 ≤ ⌊ε * D⌋ := Int.floor_nonneg.2 (by positivity)
    have h1 : (fc ε D U : ℤ) ≤ D + ⌊ε * D⌋ := by simp only [fc]; omega
    have h2 : (fc ε D U : ℝ) ≤ D + (⌊ε * D⌋ : ℤ) := by exact_mod_cast h1
    linarith [Int.floor_le (ε * D)]
  have d : (fc ε D U : ℝ) / 2 ^ n ≤ (1 + ε) * D / 2 ^ n := div_le_div_of_nonneg_right c (by positivity)
  linarith

theorem far_upper : upper (1 / 4) (2 ^ 64) 864000 62 ≤ 200.95 := by
  have cap : ⌊(1 / 4 : ℝ) * (2 ^ 64 : ℕ)⌋ = 2 ^ 62 := by rw [Int.floor_eq_iff]; norm_num
  simp only [upper, fl, fc, quarter_lead, cap, sum_range_succ, sum_range_zero]
  norm_num [Int.toNat]

set_option exponentiation.threshold 600 in
theorem row_holds : ClaimRow := by
  refine ⟨⟨fun K S hS => ?_, row_average.2.2⟩, fun K S hS => ?_,
    (bin_upper _ _ _ 62).trans (ENNReal.ofReal_le_ofReal far_upper)⟩
  · have h := lower_holds K S (1 / 4) (2 ^ 27) 864000 0 1 (by norm_num) le_rfl hS
    rw [avg_eq] at h
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
    have := logb_ge (r := len (1 / 4) (2 ^ 27) / len (1 / 4) (864000 + 1 - 1)) (a := 80) (b := 11)
      (by norm_num) (by norm_num [len])
    rw [le_div_iff₀ (by norm_num)]; push_cast at this; linarith
  · have h := lower_holds K S (1 / 4) (2 ^ 64) 864000 0 1 (by norm_num) le_rfl hS
    rw [avg_eq] at h
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
    have := logb_ge (r := len (1 / 4) (2 ^ 64) / len (1 / 4) (864000 + 1 - 1)) (a := 487) (b := 11)
      (by norm_num) (by norm_num [len])
    rw [le_div_iff₀ (by norm_num)]; push_cast at this; linarith

end LowerBounds.Timelock.Far
