import AllLive.Witness.SharpSumCuts
/-! # The bound on the cost of a release, from bounds on its main terms -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory ProbabilityTheory MomentMatching
open scoped ENNReal

theorem e1_bounds : 1 ≤ e1r εs ∧ e1r εs ≤ 1 + 1e-30 := by
  unfold e1r εs; constructor
  · rw [le_div_iff₀ (by norm_num)]; norm_num
  · rw [div_le_iff₀ (by norm_num)]; norm_num
theorem PsiE_le {x : ℝ≥0∞} {lo hi c : ℝ} (hi0 : 0 ≤ hi) (h1 : lo ≤ x.toReal) (h2 : x ≤ .ofReal hi)
    (hc : hi ^ 128 - 1 - 128 * (lo - 1) ≤ c) : PsiE 128 x ≤ .ofReal c := by
  rw [PsiE, if_neg (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hc)
  have := pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hi0 h2) 128
  rw [show (128 : ℝ) = (128 : ℕ) by norm_num, Real.rpow_natCast]; push_cast; linarith
section
variable {h : ℕ} {ε B η : ℝ} {ψ : Rule} {E : Env ψ.ψ η} {X : XiData} {y d e : ℝ}
theorem gg_le (d0 : 0 ≤ d) (e0 : 0 ≤ e) (hp : Dp h ε B ψ E X y ≤ .ofReal d) (hm : Dm h ε B ψ E X y ≤ .ofReal e)
    (he : 128 * e ≤ (1 + d) ^ 128) : gg h ε 128 B ψ E X y ≤ .ofReal ((1 + d) ^ 128) := by
  have t := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp
  refine max_le (PsiE_le (lo := 1) (hi := 1 + d) (by linarith) ?_ ?_ (by linarith))
    (PsiE_le (lo := 1 - e) (hi := 1) zero_le_one ?_ (by simp) (by linarith))
  · rw [ENNReal.toReal_add ENNReal.one_ne_top t, ENNReal.toReal_one]; linarith [ENNReal.toReal_nonneg (a := Dp h ε B ψ E X y)]
  · rw [ENNReal.ofReal_add zero_le_one d0, ENNReal.ofReal_one]; exact add_le_add_right hp _
  · rw [ENNReal.toReal_sub_of_le (show Dm h ε B ψ E X y ≤ 1 from min_le_left ..) ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith [ENNReal.toReal_le_of_le_ofReal e0 hm]
variable {l t : ℝ} (l0 : 0 ≤ l) (t0 : 0 ≤ t) (hl : l1 h ε B ψ E ≤ .ofReal (1 + l))
include l0 t0 hl
theorem Dp_le (ht : min (T1 h X y) (T2 h X y) ≤ .ofReal t) : Dp h ε B ψ E X y ≤ .ofReal (l + t + l * t) := by
  refine tsub_le_iff_right.2 ((mul_le_mul' hl (add_le_add_right ht 1)).trans_eq ?_)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one t0, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (by positivity) zero_le_one]
  congr 1; ring
theorem Dm_le (ht : T1 h X y ≤ .ofReal t) : Dm h ε B ψ E X y ≤ .ofReal (l + t + l * t) := by
  refine (min_le_right ..).trans (tsub_le_iff_right.2 ((add_le_add ht hl).trans ?_))
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add t0 (by linarith), ← ENNReal.ofReal_add (by positivity) zero_le_one]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg l0 t0])
end
theorem l1_le (h : D0 stock3of5.B rule0 env0 ≤ 1.4e-14) : l1 3 εs stock3of5.B rule0 env0 ≤ .ofReal (1 + 4.3e-14) := by
  refine ENNReal.ofReal_le_ofReal ?_
  have e := e1_bounds
  have a : (1 - 1.4e-14 : ℝ) ^ 3 ≤ (1 - D0 stock3of5.B rule0 env0) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have b : e1r εs ^ 3 ≤ (1 + 1e-30) ^ 3 := pow_le_pow_left₀ (by linarith) e.2 3
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) a)]
  exact b.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left a (by norm_num)))
/-- The level at a fine cut, with room for `l₁`. -/
def room' (k : ℕ) : ℝ := level k / 10 ^ 5 + 1e-12
theorem level_le (k : ℕ) : (level k : ℝ) / 10 ^ 5 ≤ 1 := by unfold level; split_ifs <;> norm_num
section
variable (hl : l1 3 εs stock3of5.B rule0 env0 ≤ .ofReal (1 + 4.3e-14))
include hl
theorem fine_le {i : ℕ} (hi : i < 6) : Dp 3 εs stock3of5.B rule0 env0 sharpX (sharpX.y i) ≤ .ofReal (room' (111 + 2 * i)) ∧
    Dm 3 εs stock3of5.B rule0 env0 sharpX (sharpX.y i) ≤ .ofReal (room' (111 + 2 * i)) := by
  have c : sharpX.y i = √3 * ((111 + 2 * i : ℕ) / 20) := by
    show √3 * ((cut i : ℝ) / 20) = _; rw [cut, if_pos (by omega)]
  have t := T1_le hi
  have l := level_le (111 + 2 * i)
  have r : ENNReal.ofReal (4.3e-14 + level (111 + 2 * i) / 10 ^ 5 + 4.3e-14 * (level (111 + 2 * i) / 10 ^ 5)) ≤
      .ofReal (room' (111 + 2 * i)) := ENNReal.ofReal_le_ofReal (by unfold room'; linarith)
  rw [c]
  exact ⟨(Dp_le (by norm_num) (by positivity) hl ((min_le_left ..).trans t)).trans r, (Dm_le (by norm_num) (by positivity) hl t).trans r⟩
theorem gg_fine {i : ℕ} (hi : i < 6) : gg 3 εs 128 stock3of5.B rule0 env0 sharpX (sharpX.y i) ≤ .ofReal ((1 + room' (111 + 2 * i)) ^ 128) := by
  have r : 0 ≤ room' (111 + 2 * i) := by unfold room'; positivity
  refine gg_le r r (fine_le hl hi).1 (fine_le hl hi).2 ?_
  have := one_add_mul_le_pow (a := room' (111 + 2 * i)) (by linarith) 128
  push_cast at this; linarith
theorem gg_far (y : ℝ) : gg 3 εs 128 stock3of5.B rule0 env0 sharpX y ≤ .ofReal ((1 + 0.0833) ^ 128) := by
  have t : T2 3 sharpX y ≤ .ofReal 0.08321 := by
    refine tsub_le_iff_right.2 ?_
    simp only [sharpX, lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine gg_le (e := 1) (by norm_num) zero_le_one ((Dp_le (by norm_num) (by norm_num) hl ((min_le_right ..).trans t)).trans
    (ENNReal.ofReal_le_ofReal (by norm_num))) ((min_le_left ..).trans_eq ENNReal.ofReal_one.symm) (by norm_num)
/-- The sum over the pieces of the tail. -/
theorem tails_le : ∑' i, γ1 (Set.Ioi (sharpX.y i)) * gg 3 εs 128 stock3of5.B rule0 env0 sharpX (sharpX.y (i + 1)) ≤ .ofReal 4.3e-20 := by
  have near (i : ℕ) (hi : i ∈ range 5) : γ1 (Set.Ioi (sharpX.y i)) * gg 3 εs 128 stock3of5.B rule0 env0 sharpX (sharpX.y (i + 1)) ≤
      .ofReal (0.4 * (weightAt (111 + 2 * i) / 10 ^ 30) / (1.732 * ((111 + 2 * i : ℕ) / 20)) * (1 + room' (111 + 2 * (i + 1))) ^ 128) := by
    have hi := mem_range.1 hi
    have c : sharpX.y i = √3 * ((111 + 2 * i : ℕ) / 20) := by
      show √3 * ((cut i : ℝ) / 20) = _; rw [cut, if_pos (by omega)]
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (c ▸ tail_cut (by omega) (exp_cut (by omega))) (gg_fine hl (by omega))
  have far : ∑' j, γ1 (Set.Ioi (sharpX.y (j + 5))) * gg 3 εs 128 stock3of5.B rule0 env0 sharpX (sharpX.y (j + 5 + 1)) ≤
      .ofReal (0.4 * (1431027 / 10 ^ 30) / (1.732 * (121 / 20)) * (1 + 0.0833) ^ 128 * 2) := by
    rw [← tsum_geometric_two, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_two.mul_left _)]
    refine ENNReal.tsum_le_tsum fun j => (mul_le_mul' (tail_far j) (gg_far hl _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_right_comm]
  rw [← Summable.sum_add_tsum_nat_add' (k := 5) ENNReal.summable]
  refine (add_le_add (sum_le_sum near) far).trans ?_
  have r (k : ℕ) : 0 ≤ room' k := by unfold room'; positivity
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (by positivity) (pow_nonneg (by linarith [r (111 + 2 * (i + 1))]) _),
    ← ENNReal.ofReal_add (sum_nonneg fun i _ => mul_nonneg (by positivity) (pow_nonneg (by linarith [r (111 + 2 * (i + 1))]) _))
      (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [sum_range_succ, range_zero, sum_empty, room', level, weightAt]
  norm_num
theorem main_exp : expE (ENNReal.ofReal 128 * Dp 3 εs stock3of5.B rule0 env0 sharpX (sharpX.y 0)) ≤ .ofReal 33 := by
  have d := (fine_le hl (i := 0) (by norm_num)).1
  have e : room' (111 + 2 * 0) = 0.0269 + 1e-12 := by norm_num [room', level]
  rw [e] at d
  have m : ENNReal.ofReal 128 * Dp 3 εs stock3of5.B rule0 env0 sharpX (sharpX.y 0) ≤ .ofReal (128 * (0.0269 + 1e-12)) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; exact mul_le_mul_right d _
  rw [expE, if_neg (ne_top_of_le_ne_top ENNReal.ofReal_ne_top m)]
  refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 (ENNReal.toReal_le_of_le_ofReal (by norm_num) m)).trans ?_)
  have a := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 0.0269 + 1e-12) (by norm_num [abs_le]))).2
  rw [show (128 : ℝ) = (128 : ℕ) by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le (show _ ≤ (1.027624 : ℝ) by norm_num at a ⊢; linarith) 128).trans (by norm_num)
end
theorem sumOk : SumOk := by
  intro hD hL hLD
  have hl := l1_le hD
  have e := e1_bounds
  have s : √(e1r εs) ≤ 1.0001 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [e.2]⟩
  have a : (ENNReal.ofReal (e1r εs) * sharpL stock3of5.γ 3 stock3of5.B rule0 ^ 2 + ENNReal.ofReal (6.1 * εs)) ^ (1 / 2 : ℝ) ≤
      .ofReal 1.2001e-12 := by
    have : ENNReal.ofReal (e1r εs) * sharpL stock3of5.γ 3 stock3of5.B rule0 ^ 2 + ENNReal.ofReal (6.1 * εs) ≤ .ofReal (1.2001e-12 ^ 2) := by
      refine (add_le_add_left (mul_le_mul' (ENNReal.ofReal_le_ofReal e.2) (pow_le_pow_left' hL 2)) _).trans ?_
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by unfold εs; positivity)]
      exact ENNReal.ofReal_le_ofReal (by unfold εs; norm_num)
    refine (ENNReal.rpow_le_rpow this (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_pow (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have b : l1 3 εs stock3of5.B rule0 env0 - 1 ≤ .ofReal 4.3e-14 := tsub_le_iff_left.2 (hl.trans_eq (by
    rw [ENNReal.ofReal_add zero_le_one (by norm_num), ENNReal.ofReal_one]))
  unfold Xi
  calc _ ≤ ENNReal.ofReal (128 ^ 2 / 2) * .ofReal 33 * (.ofReal 1.2001e-12 + .ofReal 1.0001 * (.ofReal 1e-13 + .ofReal 2 * .ofReal 4.3e-14)) ^ 2 +
        .ofReal 4 * .ofReal 3 * .ofReal (1 + 1e-30) * .ofReal 4.3e-20 := by
        rw [ENNReal.ofReal_ofNat 2, ENNReal.ofReal_ofNat 4, ENNReal.ofReal_ofNat 3]
        exact add_le_add (mul_le_mul' (mul_le_mul_right (main_exp hl) _) (pow_le_pow_left' (add_le_add a (mul_le_mul'
          (ENNReal.ofReal_le_ofReal s) (add_le_add hLD (mul_le_mul_right b _)))) 2))
          (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal e.2)) (tails_le hl))
    _ ≤ _ := by
      simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ← ENNReal.ofReal_pow]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
end AllLive.Witness
