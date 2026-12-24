import RimeEarned.Witness.Nine
import RimeCapped.Witness.Any.RowsLive
/-! # A sharing of the real size with no check -/
noncomputable section
namespace RimeEarned.Wit
open Classical Finset Function MeasureTheory ProbabilityTheory Real Common RimeCapped Row
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

theorem seven_mem : seven ∈ Any.rows := List.getElem_mem _
theorem seven_clip {κ : Choice} (z : κ.ζ' = 1 / 2 ^ 8) (d : κ.d0 = 1 / 2 ^ 57) (en : κ.en ≤ 2) : κ.clip (exp (33997 / 2 ^ 16)) 0.15 ≤ 1 / 2 := by
  have wide (y : ℝ) : max (κ.wide (exp (33997 / 2 ^ 16)) 0.15 y) 0 ≤ y ^ 2 / 30 := by
    refine max_le ?_ (by positivity)
    have w : (y / √(1 - 1 / 2 ^ 8)) ^ 2 = y ^ 2 * 256 / 255 := by rw [div_pow, sq_sqrt (by norm_num)]; ring
    rw [Choice.wide, z, log_exp, mul_div_assoc]
    nlinarith [sq_nonneg (y / √(1 - 1 / 2 ^ 8) - 2.25)]
  have two : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := variance_of_integral_eq_zero (X := id) (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal
    rw [variance_id_gaussianReal] at this
    exact this.symm
  have int : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have h : ∫ z, max (κ.wide (exp (33997 / 2 ^ 16)) 0.15 z) 0 ∂gaussianReal 0 1 ≤ 1 / 30 := by
    refine (integral_mono_of_nonneg (.of_forall fun z => le_max_right _ _) (int.div_const 30) (.of_forall wide)).trans_eq ?_
    rw [integral_div, two]
  have h0 : 0 ≤ ∫ z, max (κ.wide (exp (33997 / 2 ^ 16)) 0.15 z) 0 ∂gaussianReal 0 1 := integral_nonneg fun z => le_max_right _ _
  have M : exp (33997 / 2 ^ 16) ≤ 3 := (exp_le_exp.2 (by norm_num)).trans exp_one_lt_three.le
  rw [Choice.clip, d]
  refine (mul_le_mul en (add_le_add h (mul_le_mul_of_nonneg_right M (by positivity))) (add_nonneg h0 (by positivity)) (by norm_num)).trans (by norm_num)

theorem sevenFits : SevenFits := fun C => by
  intro G κ
  have F := Any.Rows.rowsFit seven seven_mem _ (Any.Wit.widest_sound seven) C (1 / 2 ^ 60) 0
  have R := F.row.1
  have e (z : ℕ) : meanRate G.ρ (G.ρ.level z) = 2 * exp (110 - 20000 * (0.07 + (z : ℝ) / 500) ^ 2) := rfl
  have top : (above G.ρ G.ρ.Z).level (above G.ρ G.ρ.Z).Z = 0.15 := show (0.07 + ((40 - 40 + 40 : ℕ) : ℝ) / 500 : ℝ) = _ by norm_num
  have en : κ.en ≤ 2 := (Rows.en_le (κ := κ) (Rows.eps_small seven.toInts 0 0) (Rows.narrow seven.toInts 0 0)).2.trans (by norm_num [Rows.enUp])
  obtain ⟨p1, p2, -, t1, t2, pc⟩ := R.pieces
  obtain ⟨o1, o2, o3, o4, o5, o6, -⟩ := R.orders
  obtain ⟨w1, w2, w3, w4, w5⟩ := F.widths
  have gp := F.pieces
  have grid : ¬ decide (seven.shape.gam = 0) = true := by decide
  rw [if_neg Bool.false_ne_true] at pc
  rw [if_neg grid] at gp
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at pc gp
  have row : Fit (above G.ρ G.ρ.Z) κ := by
    refine ⟨⟨show 1 ≤ 18 by decide, le_rfl, R.sizes.2.2⟩, R.variances, R.coarse, R.fine, R.shares,
      ⟨p1, p2, show (0 : ℝ) < 20000 by norm_num, le_rfl, le_rfl, (if_neg Bool.false_ne_true).mpr ?_⟩, R.smoothing,
      ⟨o1, o2, o3, o4, o5, o6, top ▸ seven_clip rfl rfl en⟩, ⟨show (0 : ℝ) ≤ 0.07 + _ / 500 by positivity, fun z hz => absurd hz (Nat.not_lt_zero z)⟩,
      R.passes, fun _ _ h => h, fun x s _ => ⟨show 0 * _ + 0 * _ - 0 ≤ (0 : ℝ) by simp, fun z hz => absurd hz (Nat.not_lt_zero z)⟩⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨le_trans (add_le_add le_rfl (by gcongr; exacts [t1, le_rfl])) pc.1.1, pc.1.2⟩, le_trans (add_le_add le_rfl (by gcongr; exacts [t2, le_rfl])) pc.2.1, pc.2.2⟩
  obtain ⟨D, near, -, -, key, checks, -⟩ := Any.Wit.samplers_strong (AnySet.above G (cut G.ρ (130 + 9))) κ
    (show (0 : ℝ) ≤ 2816 / 2 ^ 80 by positivity) (show (0 : ℝ) < 1 / 2 ^ 60 by positivity) le_rfl (show (0 : ℝ) < 1 / 2 ^ 57 by positivity) ∅
  refine ⟨⟨rfl, rfl, show seven.Qa = _ by decide⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨R.variances.1, R.variances.2.1.trans R.variances.2.2, R.variances.2.1, p1, p2,
      show (0 : ℝ) < 20000 by norm_num⟩, ⟨show (0 : ℝ) ≤ 0.07 + _ / 500 by positivity, fun z _ => ?_⟩, fun _ _ h => h.2⟩,
    ⟨⟨F.sizes.1, F.sizes.2.1.le, F.levels.1⟩, ⟨w1, w2, w3, fun k hk => (F.sizes.2.2 k hk).2.2⟩, fun i S hi => ⟨(w5 i S hi).1.ge, (w5 i S hi).2.ge⟩,
      fun h => absurd h grid⟩,
    ⟨⟨row, F.row.2⟩, F.sizes, F.widths, (if_neg grid).mpr ?_, F.joint, ⟨F.levels.1, fun z hz => absurd hz (Nat.not_lt_zero z)⟩,
      fun x s _ => ⟨show 0 * _ + 0 * _ - 0 ≤ (0 : ℝ) by simp, fun z hz => absurd hz (Nat.not_lt_zero z)⟩⟩, fun _ _ => Iff.rfl,
    ⟨show (1 - ((1024 : ℕ) : ℝ) / 2 ^ 10 : ℝ) = 0 by norm_num, show (1 - ((1024 : ℕ) : ℝ) / 2 ^ 10 : ℝ) = 0 by norm_num, rfl, by decide,
      .inl ⟨by decide, show (seven.Qa + 0 * _) / 38 ≤ 2 ^ 44 / 38 by decide⟩⟩,
    ⟨card_pos.2 ⟨0, mem_filter.2 ⟨show 0 ∈ range 40 by decide, ?_⟩⟩, (card_lt_card ⟨filter_subset _ _, fun h => ?_⟩).trans_eq (card_range 40)⟩,
    ⟨D, near, fails_lt (key 0 0 (fun _ => ?_) fun X => ?_) ⟨_, checks (fun _ => Fin.elim0) fun _ n => n.elim0⟩ fun _ =>
      ⟨fun _ => abs_zero.trans_le (mul_nonneg (by norm_num) p1.le), fun _ => abs_zero.trans_le (mul_nonneg (by norm_num) p2.le)⟩⟩,
    ⟨⟨RimeCapped.Wit.flat_ball, RimeCapped.Wit.flat_peak⟩, ?_⟩, ?_⟩
  · exact show (0.07 + (z : ℝ) / 500) ≤ 0.07 + ((z + 1 : ℕ) : ℝ) / 500 by push_cast; linarith
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨le_trans (add_le_add le_rfl (by gcongr; exacts [t1, le_rfl])) gp.1.1, gp.1.2⟩, le_trans (add_le_add le_rfl (by gcongr; exacts [t2, le_rfl])) gp.2.1, gp.2.2⟩
  · rw [e]
    have := one_le_exp (show 0 ≤ 110 - 20000 * (0.07 + ((0 : ℕ) : ℝ) / 500) ^ 2 by norm_num)
    have : (1 : ℝ) ≤ 2 ^ (130 + 9) := one_le_pow₀ one_le_two
    nlinarith
  · have := (mem_filter.1 (h (show 39 ∈ range 40 by decide))).2
    rw [e, ← mul_assoc, ← pow_succ] at this
    refine absurd this (not_lt.2 ((mul_le_mul_of_nonneg_right (two_pow_le _) (exp_pos _).le).trans ?_))
    rw [← exp_add, exp_le_one_iff]; norm_num
  · rw [Any.exactPiece, if_neg (show ¬ (AnySet.above G (cut G.ρ (130 + 9))).stock = true from grid)]
    exact Any.Wit.zero_gauss₂ (mul_pos (mul_pos (by norm_num) (sqrt_pos.2 w3)) w1).ne' (mul_pos (mul_pos (by norm_num) (sqrt_pos.2 w3)) w2).ne'
  · have v := sqrt_pos.2 (F.sizes.2.2 _ X.2).2.2
    exact Any.Wit.zero_gauss₂ (mul_pos (mul_pos (by norm_num) v) w1).ne' (mul_pos (mul_pos (by norm_num) v) w2).ne'
  · exact RimeCapped.Wit.admissible_of RimeCapped.Wit.quadratic (ρ := sevenRow fun _ _ => False) (by decide) _
      (v1 := seven.shape.m0 * seven.variance seven.X1) (v2 := seven.shape.m0 * seven.variance seven.X2)
      (δ := 20000 * (1 - (1 - seven.f2 / 2 ^ 10)) ^ 2 / (2 ^ 40 / seven.bB) - 20000 * (1 - (1 - seven.f2 / 2 ^ 10)) ^ 2 / (2 ^ 40 / seven.bA))
      rfl rfl rfl rfl (add_sub_cancel _ _) (by norm_num [sevenRow, seven, Any.rows, Any.Ints.variance, Any.sevenOfTen])
      (by norm_num [sevenRow, seven, Any.rows, Any.Ints.variance, Any.sevenOfTen])
      (by norm_num [sevenRow, seven, Any.rows, Any.Ints.variance, Any.sevenOfTen])
      (by norm_num [sevenRow, seven, Any.rows, Any.Ints.variance, Any.sevenOfTen, RimeCapped.Wit.expo])
  · rw [topRate, show G.ρ.Z = 40 from rfl, e, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_succ, le_div_iff₀ (by positivity), mul_right_comm, ← pow_add,
      ← exp_log (x := 2 ^ _) (by positivity), ← exp_add, exp_le_one_iff, log_pow]
    have := log_two_lt_d9
    norm_num; linarith
end RimeEarned.Wit
