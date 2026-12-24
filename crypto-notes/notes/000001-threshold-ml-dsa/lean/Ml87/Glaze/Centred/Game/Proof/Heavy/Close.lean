import Ml87.Glaze.Centred.Game.Proof.Heavy.Plan
-- A copy of `Glaze.Centred.Game.Proof.Heavy.Close` at the constants of ML-DSA-87.
/-! # The computed matrix and its rounding -/
noncomputable section
namespace Glaze.Game.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace

private theorem sum_sqrt_succ : ∀ n : ℕ, ∑ k ∈ range n, √(k + 1 : ℕ) ≤ 2 / 3 * √(n + 1 : ℕ) ^ 3
  | 0 => by rw [sum_range_zero]; positivity
  | n + 1 => by
    have a := sq_sqrt (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity)
    have b := sq_sqrt (show (0 : ℝ) ≤ (n + 1 + 1 : ℕ) by positivity)
    have a0 := sqrt_nonneg ((n + 1 : ℕ) : ℝ)
    have b0 := sqrt_nonneg ((n + 1 + 1 : ℕ) : ℝ)
    have ih := sum_sqrt_succ n
    rw [sum_range_succ]
    generalize √(n + 1 : ℕ) = x at *
    generalize √(n + 1 + 1 : ℕ) = y at *
    have e : x * (y ^ 2 - x ^ 2) = x := by rw [a, b]; push_cast; ring
    nlinarith [mul_nonneg (sq_nonneg (y - x)) (show 0 ≤ 2 * y + x by positivity)]

private theorem sum_len (f : ℕ → ℝ) : ∑ t : Fin 257, f (Twist.len t) = ∑ k ∈ range 257, f (k + 1) := by
  rw [← sum_range_reflect, ← Fin.sum_univ_eq_sum_range fun k => f (257 - 1 - k + 1)]
  exact sum_congr rfl fun t _ => by rw [Twist.len, show 257 - 1 - t.val + 1 = 257 - t.val by omega]

private theorem weight_le (t : Fin 257) (w : Twist.Reals) :
    Twist.weight t w ≤ 2.83 * Twist.root / 2 * (√(Twist.len t) + 1 / √(Twist.len t)) := by
  have r : 0 ≤ Twist.root := by unfold Twist.root; positivity
  rw [Twist.weight]
  split_ifs with h
  swap; · positivity
  have n : (0 : ℝ) < Twist.len t := Nat.cast_pos.2 (by omega)
  have p := sqrt_pos.2 n
  have s := sum_le_card_nsmul (univ.filter fun j : Fin 129 => 2 * j.val < Twist.len t) (fun j => Twist.gap (w j)) Twist.root
    fun j _ => mul_le_of_le_one_right r (min_le_left ..)
  rw [Twist.card_read_chernoff, nsmul_eq_mul] at s
  have c : (((Twist.len t + 1) / 2 : ℕ) : ℝ) ≤ (√(Twist.len t) ^ 2 + 1) / 2 := by
    rw [sq_sqrt n.le]; exact_mod_cast Nat.cast_div_le (α := ℝ) (m := Twist.len t + 1) (n := 2)
  refine (mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_right c r)) (by positivity)).trans_eq ?_
  field_simp

private theorem sum_weight (ω : Fin 257 → Twist.Reals) : ∑ t, Twist.weight t (ω t) ≤ 2.16 / 10 ^ 3 := by
  refine (sum_le_sum fun t _ => weight_le t _).trans ?_
  have a := sum_sqrt_succ 257
  have b := Twist.sum_inv_sqrt 257
  have c : √(257 : ℕ) ≤ 16.05 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have d : √(257 + 1 : ℕ) ^ 3 ≤ 16.07 ^ 3 := pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) 3
  rw [← mul_sum, sum_add_distrib, sum_len fun n => √n, sum_len fun n => 1 / √n, Twist.root]
  linarith

theorem close : Close := fun ω h v => by
  have k : ∀ t, Pingo.Scores.Kept t (Twist.stream ω t) := fun t => (h t).2
  have a := Twist.foldr_near _ _ (.piLpCongrRight 2 fun t => if (Twist.computed ω).sign t = 1 then .neg ℝ else .refl ℝ ℝ) _
    (fun t => Twist.mirrorErr_of Twist.pairErr ω t (h t).1 (h t).2) v (List.finRange 257)
  rw [← Fin.sum_univ_def, sum_add_distrib] at a
  have a' : ‖(Twist.computed ω).turn v - Twist.rot ω v‖ ≤ (2.16 / 10 ^ 3 + 3.1 / 10 ^ 6) * ‖v‖ := by
    rw [Pingo.Squares.Vectors.turn, Twist.rot]
    generalize List.finRange 257 = l at a
    exact a.trans (mul_le_mul_of_nonneg_right (add_le_add (sum_weight ω) Twist.sum_fixed) (norm_nonneg v))
  have b := (Pingo.Scores.vectors (Twist.stream ω)).column_near (S := 2 ^ 20 * 2 ^ 56) (c := 0.1778 / 2 ^ 28)
    (by exact_mod_cast Twist.squares_le k) (by positivity) v
  have c := (Pingo.Scores.vectors (Twist.stream ω)).along_near (Twist.long_of k) (List.finRange 257) v
  rw [List.length_finRange, norm_sub_rev, ← Pingo.Squares.Vectors.turn_eq] at c
  rw [Twist.computed_eq] at a'
  rw [Twist.mean_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add b c)) a').trans ?_)
  rw [← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg v)

/-- The score, by the inner product with the computed matrix and the errors of the last rounding. -/
private theorem utmost_le {ρ : Row} (h : ρ ∈ rows) (c : Chal) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x : Entry) (w : Twist .spec) :
    utmost ρ c σ x w * unit + σ * (ρ.B ^ 2 / 2) ≤ 0.0036003 + excess (Qty.lo (x.shell w)) (Qty.hi (x.shell w))
      (⟪padded ρ c σ x, Rotation.spec.mean w.word (dir x)⟫ +
        ∑ i, ∑ t, padded ρ c σ x i * dir x t / 2 ^ 14 * Qty.slip (2 ^ 26) (Rotation.spec.computed w.word i t) (w.coins i t)) := by
  have s : x.shell w < 63 := Qty.shell_lt ..
  obtain ⟨t1, t2⟩ := Qty.tables _ s
  obtain ⟨-, e2, e3, -⟩ := Qty.ends s
  have b2 : (highTable.getD (x.shell w) 0 : ℤ) ≤ 24163 := by
    unfold Qty.hi at e3
    exact_mod_cast (by linarith : (highTable.getD (x.shell w) 0 : ℝ) ≤ 24163)
  have b1 : (lowTable.getD (x.shell w) 0 : ℤ) ≤ 24163 := by
    unfold Qty.lo Qty.hi at *
    exact_mod_cast (by linarith : (lowTable.getD (x.shell w) 0 : ℝ) ≤ 24163)
  have a1 := Qty.score_le h hσ (∑ i, Qty.keyOf ρ x c i * ∑ t, w.rounded i t * x.a t) _ (Nat.cast_nonneg _) b1
  have a2 := Qty.score_le h hσ (∑ i, Qty.keyOf ρ x c i * ∑ t, w.rounded i t * x.a t) _ (Nat.cast_nonneg _) b2
  rw [show padded ρ c σ x = Qty.keyVec ρ σ x c from rfl, show dir x = Qty.dirVec x from rfl, Qty.split, Qty.excess_max e2]
  simp only [utmost, t1, t2]
  rw [max_def]
  split_ifs
  · exact a2.trans (add_le_add le_rfl (le_max_right ..))
  · exact a1.trans (add_le_add le_rfl (le_max_left ..))

private theorem coins_mgf (m : Fin 257 → Fin 257 → ℤ) (c : Fin 257 → Fin 257 → ℝ) {s : ℝ} (hs : ∑ i, ∑ j, c i j ^ 2 ≤ s ^ 2) (r a : ℝ) :
    mean (Common.unif (Fin 257 → Fin 257 → Fin (2 ^ 26)))
      (fun k => .ofReal (exp (r * ∑ i, ∑ j, c i j * Qty.slip (2 ^ 26) (m i j) (k i j) + a))) ≤
      .ofReal (exp (π / 4 * (r * s) ^ 2 + a)) := by
  have cx : Qty.Cx fun y => exp (r * y + a) := ⟨(convexOn_exp.translate_left a).comp_linearMap (LinearMap.mul ℝ ℝ r), fun _ => (exp_pos _).le⟩
  refine (Qty.coins_below m c hs _ cx).trans_eq ?_
  have i := (integrable_exp_mul_gaussianReal (μ := 0) (v := (π / 2 * s ^ 2).toNNReal) r).mul_const (exp a)
  have e := congrFun (mgf_id_gaussianReal (μ := 0) (v := (π / 2 * s ^ 2).toNNReal)) r
  simp only [mgf, id, Real.coe_toNNReal _ (show 0 ≤ π / 2 * s ^ 2 by positivity)] at e
  simp only [exp_add _ a]
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => by positivity), integral_mul_const, e]
  congr 3; ring

theorem slips : Slips := fun ρ h c σ t x hσ t0 t1 ⟨h1, h2⟩ ω j ξ hξ => by
  obtain ⟨B0, B1⟩ := (Prem.rowFacts h).B
  have β : ‖padded ρ c σ x‖ * ‖dir x‖ ≤ 4101 / 4096 * ρ.B := Qty.norm_mul_le h hσ x c h1 h2
  have weights : ∑ i, ∑ t, (padded ρ c σ x i * dir x t / 2 ^ 14) ^ 2 ≤ (4101 / 4096 * ρ.B / 2 ^ 14) ^ 2 := by
    simp only [div_pow _ (2 ^ 14 : ℝ), mul_pow (padded ρ c σ x _), ← sum_div, ← mul_sum, ← sum_mul, ← EuclideanSpace.real_norm_sq_eq]
    rw [← mul_pow]
    gcongr
  have B : 0 < ρ.B := by linarith
  refine (mean_mono _ fun k _ => ?_).trans
    ((coins_mgf (Rotation.spec.computed ω) _ weights (10 ^ 4 / ρ.B * 23.6) (-389)).trans ?_)
  · have u := utmost_le h c hσ x ⟨ω, k, j.1, j.2⟩
    have s := Qty.shell_lt (x.j + j.1) (x.j' + j.2)
    obtain ⟨t1, t2⟩ := Qty.tables _ s
    have e := Qty.ends s
    simp only [Entry.shell] at u
    have b : boundAt ρ σ x j ξ = excess (Qty.lo (shell (x.j + j.1) (x.j' + j.2))) (Qty.hi (shell (x.j + j.1) (x.j' + j.2))) ξ +
        0.0037 + ρ.B / 11 - σ * ρ.B ^ 2 / 2 := by
      simp only [boundAt, t1, t2, Qty.lo, Qty.hi, Int.cast_natCast]; norm_num
    generalize ∑ i, ∑ t, padded ρ c σ x i * dir x t / 2 ^ 14 * Qty.slip (2 ^ 26) (Rotation.spec.computed ω i t) (k i t) = y at u ⊢
    have d : 0 ≤ 2.2 / 10 ^ 3 * (4101 / 4096 * ρ.B) + max y 0 := by positivity
    have m := (Qty.excess_mono e (show ⟪padded ρ c σ x, Rotation.spec.mean ω (dir x)⟫ + y ≤
      ξ + (2.2 / 10 ^ 3 * (4101 / 4096 * ρ.B) + max y 0) by linarith [(abs_le.1 hξ).2, le_max_left y 0])).trans (Qty.excess_add e.le ..)
    rw [Qty.excess_pos d] at m
    have z : utmost ρ c σ x ⟨ω, k, j.1, j.2⟩ * unit - boundAt ρ σ x j ξ ≤ 23.6 * max y 0 - 0.0389 * ρ.B := by
      have := mul_le_mul_of_nonneg_right e.high d
      have := le_max_right y 0
      rw [b]; linarith
    generalize utmost ρ c σ x ⟨ω, k, j.1, j.2⟩ * unit - boundAt ρ σ x j ξ = E at z
    rcases le_total E 0 with n | p
    · exact (tsub_eq_zero_of_le (ENNReal.ofReal_le_one.2 (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos t0 n)))).trans_le zero_le
    have y0 : 0 ≤ y := by
      by_contra n
      rw [max_eq_right (not_le.1 n).le] at z
      linarith
    rw [max_eq_left y0] at z
    have ts : t ≤ 10 ^ 4 / ρ.B := by rw [le_div_iff₀ B]; nlinarith
    refine tsub_le_self.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ((mul_le_mul ts z p (by positivity)).trans_eq ?_)))
    field_simp; ring
  · have e : π / 4 * (10 ^ 4 / ρ.B * 23.6 * (4101 / 4096 * ρ.B / 2 ^ 14)) ^ 2 + -389 ≤ 215 * -log 2 := by
      rw [show 10 ^ 4 / ρ.B * 23.6 * (4101 / 4096 * ρ.B / 2 ^ 14) = 10 ^ 4 * 23.6 * (4101 / 4096) / 2 ^ 14 by field_simp]
      linarith [pi_lt_d2, log_two_lt_d9]
    refine (ENNReal.ofReal_le_ofReal (exp_le_exp.2 e)).trans_eq ?_
    rw [show (215 : ℝ) = (215 : ℕ) by norm_num, exp_nat_mul, exp_neg, exp_log two_pos, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end Glaze.Game.Heavy
