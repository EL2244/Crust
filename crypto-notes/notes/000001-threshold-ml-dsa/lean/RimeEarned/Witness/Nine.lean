import RimeEarned.Witness.Bare
import RimeCapped.Witness.RowsAdmitOf
import RimeCapped.Witness.Quadratic
import RimeCapped.Proof.Rows.All
/-! # A row of the real size with no check -/
noncomputable section
namespace RimeEarned.Wit
open Classical Finset Function MeasureTheory ProbabilityTheory Real Common RimeCapped Row
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

theorem nine_coarse : (∀ a, normaliser 21824 (13333 ^ 2 - 0 * 7000 ^ 2) a ≤ 1.0013 / 21824) ∧
    0.06 ≤ (16 * ((24 : ℕ+) : ℕ) / (q * (1.0013 / 21824)) : ℝ) ^ 1536 := by
  have h : Rows.wave 21824 (13333 ^ 2) < 1 ∧ Rows.lattice 21824 (13333 ^ 2) ≤ 10013 / 10000 := by decide +kernel
  refine ⟨fun a => ?_, Rows.kept_often (by rw [show ((24 : ℕ+) : ℕ) = 24 from rfl]; norm_num [q])⟩
  have n := Rows.normaliser_le_lattice (d := 21824) (by norm_num) (by norm_num [q]) (v := 13333 ^ 2) (by norm_num) h.1 a
  have b := (Rat.cast_le (K := ℝ)).2 h.2
  rw [zero_mul, sub_zero]
  push_cast at n b
  exact le_trans (by norm_num at n ⊢; exact n) ((div_le_div_of_nonneg_right b (by norm_num)).trans (by norm_num))
theorem nine_fine (a : ℝ) : (1 + 1 / 2 ^ 20) * normaliser 5456 ((1 - 0) * 7000 ^ 2 * (13333 ^ 2 - 7000 ^ 2) / (13333 ^ 2 - 0 * 7000 ^ 2)) a ^ (6 * 34) ≤
    (1.001 / 5456 : ℝ) ^ (6 * 34) := by
  have h := RimeCapped.Wit.grid_le (d := 5456) (v := (1 - 0) * 7000 ^ 2 * (13333 ^ 2 - 7000 ^ 2) / (13333 ^ 2 - 0 * 7000 ^ 2)) (by norm_num) (by norm_num) a
  have h0 := Rows.normaliser_nonneg 5456 ((1 - 0) * 7000 ^ 2 * (13333 ^ 2 - 7000 ^ 2) / (13333 ^ 2 - 0 * 7000 ^ 2)) a
  generalize normaliser _ _ a = N at h h0
  generalize e : 6 * 34 = n
  calc (1 + 1 / 2 ^ 20) * N ^ n ≤ (1 + 1 / 2 ^ 20) ^ n * N ^ n := by
        gcongr; exact le_self_pow₀ (by norm_num) (by omega)
    _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num)) _
theorem nine_clip : nineChoice.clip 1.397 0.1 ≤ 1 / 2 := by
  have wide (z : ℝ) : max (nineChoice.wide 1.397 0.1 z) 0 ≤ z ^ 2 / 30 := by
    refine max_le ?_ (by positivity)
    have l := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.397 by norm_num)
    have w : (z / √(1 - 1 / 2 ^ 8)) ^ 2 = z ^ 2 * 256 / 255 := by rw [div_pow, sq_sqrt (by norm_num)]; ring
    change 0.1 * z / √(1 - 1 / 2 ^ 8) + 0.1 ^ 2 / 2 - log 1.397 ≤ _
    rw [mul_div_assoc]
    norm_num at l
    nlinarith [sq_nonneg (z / √(1 - 1 / 2 ^ 8) - 1.5)]
  have two : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal
    rw [variance_id_gaussianReal] at this
    exact this.symm
  have int : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have h : ∫ z, max (nineChoice.wide 1.397 0.1 z) 0 ∂gaussianReal 0 1 ≤ 1 / 30 := by
    refine (integral_mono_of_nonneg (.of_forall fun z => le_max_right _ _) (int.div_const 30) (.of_forall wide)).trans_eq ?_
    rw [integral_div, two]
  have h0 : 0 ≤ ∫ z, max (nineChoice.wide 1.397 0.1 z) 0 ∂gaussianReal 0 1 := integral_nonneg fun z => le_max_right _ _
  have en : nineChoice.en ≤ 2 := (Rows.en_le (κ := nineChoice) (Rows.eps_small (rows[0]'(by decide)) 0 0) (Rows.narrow (rows[0]'(by decide)) 0 0)).2.trans
    (by norm_num [Rows.enUp])
  refine (mul_le_mul en (add_le_add h (show _ ≤ (1.397 : ℝ) * (1 / 2 ^ 57) from le_rfl))
    (add_nonneg h0 (show (0 : ℝ) ≤ 1.397 * (1 / 2 ^ 57) by positivity)) (by norm_num)).trans (by norm_num)
theorem nine_fit : Fit (above nine nine.Z) nineChoice := by
  have e : (above nine nine.Z).level (above nine nine.Z).Z = 0.1 := by norm_num [nine, shape]
  refine ⟨by decide, by norm_num [nine, shape], ?_, ⟨by norm_num [nine, shape], ?_⟩, by norm_num [nine, shape], by norm_num [nine, shape],
    ⟨by norm_num [nine, shape, nineChoice], ⟨(Rows.eps_small (rows[0]'(by decide)) 0 0).1, Rows.half_pow_le (by norm_num)⟩, by norm_num [nineChoice],
      by norm_num [nineChoice], (one_div_pos.2 (pow_pos two_pos 300)).le,
      Rows.smooth_of _ _ (by norm_num [nine, shape, nineChoice]) (by norm_num [nine, shape, nineChoice]) (by norm_num [nine, shape, nineChoice]) le_rfl⟩,
    ⟨by norm_num [nine, shape], by norm_num [nineChoice], by norm_num [nineChoice], by norm_num [nineChoice, Choice.a0], by norm_num [nineChoice],
      by norm_num [nineChoice], e ▸ nine_clip⟩, ⟨by norm_num [nine, shape], fun z hz => absurd hz (Nat.not_lt_zero z)⟩, fun _ h => h, fun _ _ h => h,
    fun x s _ => ⟨by simp [Row.excess, nine, shape], fun z hz => absurd hz (Nat.not_lt_zero z)⟩⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨nine_coarse, nine_coarse⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨nine_fine, nine_fine⟩

theorem nineFits : NineFits := by
  have F := nine_fit
  have e (z : ℕ) : meanRate nine (nine.level z) = 2 * exp (125 - 40000 * (0.05 + (z : ℝ) / 800) ^ 2) := rfl
  obtain ⟨D, near, pos⟩ := RimeCapped.Wit.samplers (above nine (cut nine 130)) nineChoice (by norm_num [nineChoice]) (by norm_num [nineChoice]) le_rfl
    (by norm_num [nineChoice])
  refine ⟨⟨⟨rfl, rfl, rfl, rfl⟩, by norm_num [nine, shape], ⟨by norm_num [nine, shape], fun z _ => ?_⟩, fun _ _ h => h.2⟩, F,
    ⟨rfl, rfl, rfl, by decide, .inl ⟨by decide, by simp [price, nine, shape]⟩⟩,
    ⟨card_pos.2 ⟨0, mem_filter.2 ⟨show 0 ∈ range 40 by decide, ?_⟩⟩, (card_lt_card ⟨filter_subset _ _, fun h => ?_⟩).trans_eq (card_range 40)⟩,
    ⟨D, near, pos 0 (Any.Wit.zero_gauss₂ (show (1024 * 5.19 : ℝ) ≠ 0 by norm_num) (show (1024 * 1.721 : ℝ) ≠ 0 by norm_num)) Fin.elim0
      (fun i => i.elim0) ⟨fun i => by simp [real]; norm_num, fun i => by simp [real]; norm_num⟩⟩,
    ⟨⟨RimeCapped.Wit.flat_ball, RimeCapped.Wit.flat_peak⟩, ?_⟩, ?_⟩
  · exact show (0.05 + (z : ℝ) / 800) ≤ 0.05 + ((z + 1 : ℕ) : ℝ) / 800 by push_cast; linarith
  · rw [e]
    have := one_le_exp (show 0 ≤ 125 - 40000 * (0.05 + ((0 : ℕ) : ℝ) / 800) ^ 2 by norm_num)
    have : (1 : ℝ) ≤ 2 ^ 130 := one_le_pow₀ one_le_two
    nlinarith
  · have := (mem_filter.1 (h (show 39 ∈ range 40 by decide))).2
    rw [e, ← mul_assoc, ← pow_succ] at this
    refine absurd this (not_lt.2 ((mul_le_mul_of_nonneg_right (two_pow_le _) (exp_pos _).le).trans ?_))
    rw [← exp_add, exp_le_one_iff]; norm_num
  · exact RimeCapped.Wit.admissible_of RimeCapped.Wit.quadratic (ρ := shape fun _ _ => False) (by decide) _ (v1 := 5.19 ^ 2) (v2 := 1.721 ^ 2)
      (δ := 40000 * (1 - 0) ^ 2 / 7000 ^ 2 - 40000 * (1 - 0) ^ 2 / 13333 ^ 2) (sqrt_sq (by norm_num [shape])).symm
      (sqrt_sq (by norm_num [shape])).symm rfl rfl
      (add_sub_cancel _ _) (by norm_num [shape]) (by norm_num [shape]) (by norm_num [shape]) (by norm_num [shape, RimeCapped.Wit.expo])
  · rw [topRate, e, ← mul_assoc, ← pow_succ, le_div_iff₀ (by positivity), mul_right_comm, ← pow_add, ← exp_log (x := 2 ^ _) (by positivity), ← exp_add,
      exp_le_one_iff, log_pow]
    have := log_two_lt_d9
    norm_num [nine, shape]; linarith
end RimeEarned.Wit
