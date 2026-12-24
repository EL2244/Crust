import RimeCapped.Witness.SmallParts
/-! # The small row meets the premises -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset MeasureTheory ProbabilityTheory Real Common Row
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

theorem small_en : smallChoice.en ≤ 4 := by
  have e : exp (1 / 2 * 1 ^ 2 / (2 * (1 - 1 / 2))) ≤ 3 := (exp_le_exp.2 (by norm_num)).trans exp_one_lt_three.le
  have p : (gaussianReal 0 1).real {z | 1 * √(1 / 4) < |z|} ≤ 1 := measureReal_le_one
  have r : √(1 / 4 : ℝ) = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have t : (1 / 2 ^ 240 : ℝ) ≤ 1 / 2 ^ 10 := by gcongr <;> norm_num
  have t0 : (0 : ℝ) ≤ 1 / 2 ^ 240 := by positivity
  change (1 + (1 / 2 ^ 240 * exp (1 / 2 * 1 ^ 2 / (2 * (1 - 1 / 2))) + (1 + 1 / 2 ^ 240) * (gaussianReal 0 1).real {z | 1 * √(1 / 4) < |z|}) /
    √(1 / 4)) / (1 - 1 / 2 ^ 240) ≤ 4
  generalize (1 / 2 ^ 240 : ℝ) = ε at *
  generalize (gaussianReal 0 1).real {z | 1 * √(1 / 4) < |z|} = y at *
  rw [r, div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left e t0, mul_le_mul_of_nonneg_left p (add_nonneg zero_le_one t0)]
theorem small_wide (z : ℝ) : max (smallChoice.wide 3 0.275 z) 0 ≤ z ^ 2 / 30 := by
  refine max_le ?_ (by positivity)
  have l : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).2 exp_one_lt_three.le
  have w : (z / √(1 - 1 / 4)) ^ 2 = z ^ 2 * 4 / 3 := by rw [div_pow, sq_sqrt (by norm_num)]; ring
  change 0.275 * z / √(1 - 1 / 4) + 0.275 ^ 2 / 2 - log 3 ≤ _
  rw [mul_div_assoc]
  nlinarith [sq_nonneg (z / √(1 - 1 / 4) - 5.5)]
theorem small_clip : smallChoice.clip 3 0.275 ≤ 1 / 2 := by
  have two : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal
    rw [variance_id_gaussianReal] at this
    exact this.symm
  have int : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have h : ∫ z, max (smallChoice.wide 3 0.275 z) 0 ∂gaussianReal 0 1 ≤ 1 / 30 := by
    refine (integral_mono_of_nonneg (.of_forall fun z => le_max_right _ _) (int.div_const 30) (.of_forall small_wide)).trans_eq ?_
    rw [integral_div, two]
  have h0 : 0 ≤ ∫ z, max (smallChoice.wide 3 0.275 z) 0 ∂gaussianReal 0 1 := integral_nonneg fun z => le_max_right _ _
  refine (mul_le_mul small_en (add_le_add h (show _ ≤ (3 : ℝ) * (1 / 2 ^ 57) from le_rfl))
    (add_nonneg h0 (show (0 : ℝ) ≤ 3 * (1 / 2 ^ 57) by positivity)) (by norm_num)).trans (by norm_num)

theorem smallFits : SmallFits := fun m h1 h2 => by
  refine ⟨⟨one_le_two, le_rfl, h2, show 32 * 4 ∣ 523776 by norm_num⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, small_good⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, small_clip⟩, ⟨?_, fun z hz => absurd hz (Nat.not_lt_zero z)⟩, fun c hc => ⟨hc, peak_ball hc⟩,
    fun I c hc => ⟨hc, small_admissible (peak_ball hc) I⟩, fun x s h => ⟨sub_nonpos.2 h, fun z hz => absurd hz (Nat.not_lt_zero z)⟩⟩
  · norm_num [small]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨small_coarse (by norm_num), small_rate⟩, small_coarse le_rfl, small_rate⟩
  · norm_num [small]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨fun a => small_power (normaliser_nonneg ..) (small_fine (.inl rfl) a) h1,
      fun a => small_power (normaliser_nonneg ..) (small_fine (.inr rfl) a) h1⟩
  · norm_num [small]
  · norm_num [small]
  · norm_num [small, smallChoice]
  · exact show (0 : ℝ) ≤ 1 / 2 ^ 240 by positivity
  · exact show (1 / 2 ^ 240 : ℝ) ≤ 1 / 2 ^ 30 by gcongr <;> norm_num
  · norm_num [smallChoice]
  · norm_num [smallChoice]
  · exact show (0 : ℝ) ≤ 1 / 2 ^ 200 by positivity
  all_goals norm_num [small, smallChoice, Choice.a0]
end RimeCapped.Wit
