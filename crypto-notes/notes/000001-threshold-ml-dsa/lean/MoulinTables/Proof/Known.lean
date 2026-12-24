import MoulinTables.Proof.Shifts
import MoulinCores.Proof.Verdict
import TwoRound.Proof.RoundingTail

/-! # Lemma 4 in three rounds: the known errors -/
noncomputable section
namespace MoulinTables
open Common Finset Classical
open MoulinCores (Chal bits)
namespace Known

theorem prime_pos : (0 : ℝ) < prime := by norm_num
/-- The error of a scaled piece, times `P`. -/
theorem scaled_error (a υ : Fp) : (scaled (a, υ) : ℝ) - 2 ^ 22 * a.val / prime = TwoRound.roundErr prime (2 ^ 22) a.val 0 υ.val / prime := by
  rw [TwoRound.roundErr, scaled, mul_comm (2 ^ 22) a.val, add_zero]
  have := prime_pos
  generalize (a.val * 2 ^ 22 + υ.val) / prime = k
  generalize a.val = x
  generalize prime = P at this ⊢
  push_cast; field_simp; ring
/-- Rounding to the nearest integer. -/
theorem half_error (x n : ℕ) : |(((x + 2 ^ n) / 2 ^ (n + 1) : ℕ) : ℝ) - x / 2 ^ (n + 1)| ≤ 1 / 2 := by
  have h := Nat.div_add_mod (x + 2 ^ n) (2 ^ (n + 1))
  have m := (Nat.mod_lt (x + 2 ^ n) (show 0 < 2 ^ (n + 1) by positivity)).le
  generalize (x + 2 ^ n) / 2 ^ (n + 1) = k at h ⊢
  generalize (x + 2 ^ n) % 2 ^ (n + 1) = ρ at h m
  have h : (2 : ℝ) ^ (n + 1) * k + ρ = x + 2 ^ n := by exact_mod_cast h
  have m : (ρ : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast m
  have m0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have p : (0 : ℝ) < 2 ^ n := by positivity
  rw [show (k : ℝ) - x / 2 ^ (n + 1) = (2 ^ n - ρ) / 2 ^ (n + 1) by field_simp; linarith, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (n + 1)),
    div_le_iff₀ (by positivity), abs_le]
  rw [pow_succ] at m ⊢
  constructor <;> linarith
theorem up_error (v : Short) : |(up v : ℝ) - prime * v.val / 2 ^ 17| ≤ 1 / 2 := by
  have := half_error (prime * v.val) 16
  rwa [Nat.cast_mul] at this
theorem widened_error (e : Dial) : |(widened e : ℝ) - prime * e.val / 2 ^ 22| ≤ 1 / 2 := by
  have := half_error (prime * e.val) 21
  rwa [Nat.cast_mul] at this

set_option exponentiation.threshold 400 in
theorem tail_small : 2 * Real.exp (-(2 * 10.9 ^ 2)) ≤ bits 340 := by
  have b := MoulinCores.Threshold.bits_nat 340
  have l := Real.log_two_lt_d9
  have e : (2 : ℝ) ^ 341 = Real.exp (341 * Real.log 2) := by rw [← Real.exp_log (show (0 : ℝ) < 2 ^ 341 by positivity), Real.log_pow]; norm_num
  have : Real.exp (-(2 * 10.9 ^ 2)) ≤ 1 / 2 ^ 341 := by
    rw [e, one_div, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
  push_cast at b
  rw [b, show (1 : ℝ) / 2 ^ 340 = 2 * (1 / 2 ^ 341) by rw [pow_succ _ 340]; field_simp]
  linarith

theorem rare (m : ℕ) (a : Fin m → Fp) (e : Dial) :
    (unif (Fin m → Fp)).toOuterMeasure {υ | ¬ Face.Small ⟨fun U => (a U, υ U), e⟩} ≤ .ofReal (bits 340) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : {υ : Fin 0 → Fp | ¬ Face.Small ⟨fun U => (a U, υ U), e⟩} = ∅ := by
      ext υ; simp [Face.Small, Face.error]; norm_num
    simp [this]
  have P0 := prime_pos
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have t := TwoRound.roundingTail prime (2 ^ 22) m a (fun _ => 0) (fun _ => true) (10.9 * √(m + 1) * prime) (by positivity)
  have same : {υ : Fin m → Fp | ¬ Face.Small ⟨fun U => (a U, υ U), e⟩} = {U : Fin m → Fin prime | 10.9 * √(m + 1) * prime <
      |∑ k, if true then (TwoRound.roundErr prime (2 ^ 22) (a k).val ((0 : Fin (2 ^ 22)) : ℕ) (U k) : ℝ) else 0|} := by
    ext υ
    simp only [Face.Small, Face.error, scaled_error, Set.mem_setOf_eq, not_le, ← sum_div, abs_div, abs_of_pos P0, lt_div_iff₀ P0, if_true]
    rfl
  rw [same]
  refine (ENNReal.le_ofReal_iff_toReal_le ((MoulinCores.Threshold.chance_le_one _ _).trans_lt ENNReal.one_lt_top).ne
    (MoulinCores.Threshold.bits_pos _).le).2 (t.trans (le_trans ?_ tail_small))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
  simp only [filter_true, card_univ, Fintype.card_fin, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ m + 1 by positivity)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos P0]

theorem small (m : ℕ) (r : Cover m) (φ : Face m) (c : Chal) (hc : Fit c) (hφ : φ.Small) :
    |knownError r φ c| ≤ 10.9 * √(m + 1) / 2 ^ 22 + 25 * (m + 2) / prime := by
  have P0 := prime_pos
  have one (i) : |∑ U, ((up (r.known U i) : ℝ) - prime * (r.known U i).val / 2 ^ 17) + ((up (r.reply i) : ℝ) - prime * (r.reply i).val / 2 ^ 17)| ≤
      ((m : ℝ) + 1) / 2 := by
    refine (abs_add_le _ _).trans ?_
    have := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun U (_ : U ∈ univ) => up_error (r.known U i))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith [up_error (r.reply i)]
  have w : ∑ i, |(c i : ℝ)| ≤ 49 := by exact_mod_cast hc.2.2
  have all : |∑ i, c i * (∑ U, ((up (r.known U i) : ℝ) - prime * (r.known U i).val / 2 ^ 17) +
      ((up (r.reply i) : ℝ) - prime * (r.reply i).val / 2 ^ 17))| ≤ 49 * (((m : ℝ) + 1) / 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans
      ((sum_mul univ (fun i => |(c i : ℝ)|) (((m : ℝ) + 1) / 2)).symm.trans_le (mul_le_mul_of_nonneg_right w (by positivity))))
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (one i) (abs_nonneg _)
  have last := widened_error φ.reply
  simp only [knownError]
  rw [Face.Small] at hφ
  generalize (∑ i, c i * (∑ U, ((up (r.known U i) : ℝ) - prime * (r.known U i).val / 2 ^ 17) +
      ((up (r.reply i) : ℝ) - prime * (r.reply i).val / 2 ^ 17))) = x at all ⊢
  generalize (widened φ.reply : ℝ) - prime * φ.reply.val / 2 ^ 22 = y at last ⊢
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have a : |x + y| / prime ≤ 25 * (m + 2) / prime := div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) P0.le
  have b : |φ.error| / 2 ^ 22 ≤ 10.9 * √(m + 1) / 2 ^ 22 := by gcongr
  calc _ = |(x + y) / prime - φ.error / 2 ^ 22| := by congr 1; ring
    _ ≤ |(x + y) / prime| + |φ.error / 2 ^ 22| := abs_sub _ _
    _ ≤ _ := by rw [abs_div, abs_div, abs_of_pos P0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 22)]; linarith

theorem circle_three : 0 < Row.three.circle := by norm_num [Row.circle, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂]
theorem le_margin (m : ℕ) : 10.9 * √(m + 1) / 2 ^ 22 + 25 * (m + 2) / prime ≤ margin m / Row.three.circle := by
  have := Int.le_ceil (2 ^ 40 * (Row.three.level / Row.three.circle + 10.9 * √(m + 1) / 2 ^ 22 + 25 * (m + 2) / prime))
  rw [margin, sub_div, mul_div_cancel_left₀ _ circle_three.ne', lead, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith
end Known

theorem knownErrors : KnownErrors := fun m =>
  ⟨Known.rare m, fun r φ c hc hφ => (Known.small m r φ c hc hφ).trans (Known.le_margin m)⟩

end MoulinTables
