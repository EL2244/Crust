import RerandomisableKeys.TablesExp
/-! The step weights tm, and the centre of a line. W = V / 16 and p = (a - c V) / 16. -/
namespace EitherOrderSigning.ManyMessageSet.Tables
open Real
/-- the window of V / 16 that the norm tests give -/
def Win (W : ℝ) : Prop := 34800000 ≤ W ∧ W ≤ 38175000
theorem ln2 : 0.6931471803 ≤ log 2 ∧ log 2 ≤ 0.6931471808 := ⟨log_two_gt_d9.le, log_two_lt_d9.le⟩
theorem div_bounds (a : ℤ) {b : ℤ} (h : 0 < b) : ((a / b : ℤ) : ℝ) ≤ a / b ∧ (a : ℝ) / b < (a / b : ℤ) + 1 := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast h
  rw [le_div_iff₀ b0, div_lt_iff₀ b0]
  exact ⟨by exact_mod_cast Int.ediv_mul_le a h.ne', by exact_mod_cast Int.lt_ediv_add_one_mul_self a h⟩
/-- 2 ^ 32 / E -/
noncomputable def invE (W : ℝ) : ℝ := 2 ^ 32 * √(W * log 2 / 2 ^ 26 / π)
theorem invE_sq {W} (h : Win W) : 60647851920 * W ≤ invE W ^ 2 ∧ invE W ^ 2 ≤ 60647852020 * W := by
  have := ln2; have p1 := pi_gt_d20; have p2 := pi_lt_d20; have w := h.1
  rw [invE, mul_pow, sq_sqrt (by positivity), show (2 ^ 32) ^ 2 * (W * log 2 / 2 ^ 26 / π) = 2 ^ 38 * log 2 / π * W by ring]
  exact ⟨mul_le_mul_of_nonneg_right ((le_div_iff₀ pi_pos).2 (by linarith)) (by linarith),
    mul_le_mul_of_nonneg_right ((div_le_iff₀ pi_pos).2 (by linarith)) (by linarith)⟩
theorem invE_range {W} (h : Win W) : 1452000000 ≤ invE W ∧ invE W ≤ 1521600000 := by
  have := invE_sq h; have := h.1; have := h.2; have i : 0 ≤ invE W := by unfold invE; positivity
  exact ⟨le_of_sq_le_sq' (by nlinarith) i, le_of_sq_le_sq' (by nlinarith) (by norm_num)⟩
  where le_of_sq_le_sq' {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (b0 : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h b0).2
theorem iE_near {W} (h : Win W) : invE W - 24 ≤ iE ⌊W⌋ ∧ iE ⌊W⌋ ≤ invE W + 1 := by
  have s := invE_sq h; have r := invE_range h; have := h.1; have := h.2
  have f1 := Int.floor_le W; have f2 := Int.lt_floor_add_one W
  have v0 : 0 ≤ ⌊W⌋ := Int.floor_nonneg.2 (by linarith)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 60647851967 * ⌊W⌋ by positivity)
  have e : (n : ℝ) = 60647851967 * ⌊W⌋ := by exact_mod_cast hn.symm
  rw [iE, hn, Int.sqrt_natCast]
  have a : (n.sqrt : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have b : (n : ℝ) < (n.sqrt + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have c := Nat.cast_nonneg (α := ℝ) n.sqrt
  push_cast; constructor
  · have := (abs_le_of_sq_le_sq' (a := invE W - 23) (b := n.sqrt + 1) (by nlinarith) (by linarith)).2; linarith
  · exact (abs_le_of_sq_le_sq' (by nlinarith) (by linarith)).2
theorem rV_near {W} (h : Win W) : (rV ⌊W⌋ : ℝ) * ⌊W⌋ ≤ 2 ^ 57 ∧ 2 ^ 57 < (rV ⌊W⌋ + 1 : ℝ) * ⌊W⌋ := by
  have v : (0 : ℤ) < ⌊W⌋ := Int.floor_pos.2 (by linarith [h.1])
  have a : rV ⌊W⌋ * ⌊W⌋ ≤ 2 ^ 57 := Int.ediv_mul_le _ v.ne'
  have b : 2 ^ 57 < (rV ⌊W⌋ + 1) * ⌊W⌋ := Int.lt_ediv_add_one_mul_self _ v
  exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
/-- the integer exponent against the true one -/
theorem expo {W p : ℝ} (h : Win W) (hp : |p| ≤ 0.50001 * W) (u : ℤ) :
    let e : ℤ := ⌊W⌋ * u ^ 2 + 2 * ⌊p⌋ * u + (⌊p⌋ ^ 2 / 2 ^ 20 * rV ⌊W⌋ / 2 ^ 37 + 2)
    0 ≤ e ∧ W * (u + p / W) ^ 2 - (u ^ 2 + 2 * |(u : ℝ)| + 0.11) ≤ e ∧ e ≤ W * (u + p / W) ^ 2 + (2 * |(u : ℝ)| + 3.3) := by
  intro e
  have w1 := h.1; have w2 := h.2; have r := rV_near h
  have f1 := Int.floor_le W; have f2 := Int.lt_floor_add_one W; have g1 := Int.floor_le p; have g2 := Int.lt_floor_add_one p
  have d1 := div_bounds (⌊p⌋ ^ 2) (b := 2 ^ 20) (by norm_num)
  have d2 := div_bounds (⌊p⌋ ^ 2 / 2 ^ 20 * rV ⌊W⌋) (b := 2 ^ 37) (by norm_num)
  have n1 : (0 : ℝ) ≤ (⌊p⌋ ^ 2 / 2 ^ 20 : ℤ) := by exact_mod_cast Int.ediv_nonneg (sq_nonneg _) (by norm_num)
  have ee : (e : ℝ) = ⌊W⌋ * u ^ 2 + 2 * ⌊p⌋ * u + ((⌊p⌋ ^ 2 / 2 ^ 20 * rV ⌊W⌋ / 2 ^ 37 : ℤ) + 2) := by simp only [e]; push_cast; ring
  rw [← Int.cast_nonneg_iff (R := ℝ), ee]
  have c0 : (0 : ℝ) ≤ (⌊p⌋ ^ 2 / 2 ^ 20 * rV ⌊W⌋ / 2 ^ 37 : ℤ) := Int.cast_nonneg (Int.ediv_nonneg (mul_nonneg (Int.ediv_nonneg (sq_nonneg _) (by norm_num))
    (Int.ediv_nonneg (by norm_num) (Int.floor_nonneg.2 (by linarith)))) (by norm_num))
  clear ee; clear_value e
  generalize (⌊p⌋ ^ 2 / 2 ^ 20 * rV ⌊W⌋ / 2 ^ 37 : ℤ) = c at *; generalize (⌊p⌋ ^ 2 / 2 ^ 20 : ℤ) = m at *
  push_cast at d1 d2
  generalize (⌊W⌋ : ℝ) = V at *; generalize (⌊p⌋ : ℝ) = a at *; generalize (rV ⌊W⌋ : ℝ) = R at *; generalize (c : ℝ) = c at *; generalize (m : ℝ) = m at *
  have pa := abs_le.1 hp
  have V0 : 0 < V := by linarith
  have R0 : 0 ≤ R := by nlinarith
  have R1 : R ≤ 4200000000 := by nlinarith
  have a2 : a ^ 2 ≤ 4e14 := by nlinarith
  -- c V against a ^ 2
  have c1 : c * V ≤ a ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left r.1 n1, mul_le_mul_of_nonneg_right d2.1 V0.le]
  have c2 : a ^ 2 ≤ (c + 1.1) * V := by
    nlinarith [mul_le_mul_of_nonneg_left r.2.le n1, mul_le_mul_of_nonneg_right d2.2.le V0.le]
  have q : W * (u + p / W) ^ 2 = W * u ^ 2 + 2 * p * u + p ^ 2 / W := by field_simp; ring
  have θ0 := sub_nonneg.2 g1; have θ1 : 0 ≤ a + 1 - p := by linarith
  have a3 : a ^ 2 ≤ p ^ 2 + (1.00002 * W + 1) := by nlinarith [mul_nonneg θ0 (show 0 ≤ 1.00002 * W + 1 + p + a by linarith)]
  have a4 : p ^ 2 ≤ a ^ 2 + 1.00002 * W := by nlinarith [mul_nonneg θ0 (show 0 ≤ 1.00002 * W - p - a by linarith)]
  have a5 : p ^ 2 ≤ 0.2501 * W ^ 2 := by nlinarith
  have c3 : c ≤ 0.26 * W := le_of_mul_le_mul_right (by nlinarith) V0
  have k1 : c - 1.3 ≤ p ^ 2 / W := by rw [le_div_iff₀ (by linarith)]; nlinarith [mul_le_mul_of_nonneg_left f2.le c0]
  have k2 : p ^ 2 / W ≤ c + 2.11 := by rw [div_le_iff₀ (by linarith)]; nlinarith [mul_le_mul_of_nonneg_left f1 (show 0 ≤ c + 1.1 by linarith)]
  have u1 := le_abs_self (u : ℝ); have u2 := neg_abs_le (u : ℝ); have u0 := abs_nonneg (u : ℝ)
  refine ⟨le_of_mul_le_mul_right ?_ V0, ?_, ?_⟩
  · nlinarith [sq_nonneg (V * u + a)]
  · rw [q]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 u1), sq_nonneg (u : ℝ)]
  · rw [q]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (show 0 ≤ |(u : ℝ)| + u by linarith), sq_nonneg (u : ℝ)]
/-- 2 ^ 32 g / E at distance u + p / W from the centre -/
noncomputable def G (W p : ℝ) (u : ℤ) : ℝ := invE W * exp (-(W * log 2 / 2 ^ 26) * (u + p / W) ^ 2)
theorem exp_neg_le {x y : ℝ} (h : 0 < 1 + y) (l : x ≤ -y) : exp x * (1 + y) ≤ 1 := by
  have := add_one_le_exp y
  calc _ ≤ exp (-y) * exp y := mul_le_mul (exp_le_exp.2 l) (by linarith) h.le (exp_pos _).le
    _ = 1 := by rw [← exp_add]; simp
theorem exp_mul_le {a b y : ℝ} (h : a - y ≤ b) : exp a * (1 - y) ≤ exp b :=
  (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-y)]) (exp_pos a).le).trans (le_of_eq_of_le (exp_add a (-y)).symm (exp_le_exp.2 h))
theorem tm_near {W p : ℝ} (h : Win W) (hp : |p| ≤ 0.50001 * W) (u : ℤ) :
    0 ≤ tm ⌊W⌋ ⌊p⌋ u ∧ G W p u - 120 ≤ tm ⌊W⌋ ⌊p⌋ u ∧ tm ⌊W⌋ ⌊p⌋ u ≤ G W p u + 100 := by
  obtain ⟨e0, e1, e2⟩ := expo h hp u
  have w1 := h.1; have w2 := h.2; have l := ln2; have i := iE_near h; have r := invE_range h
  rw [tm, G]
  generalize ⌊W⌋ * u ^ 2 + 2 * ⌊p⌋ * u + (⌊p⌋ ^ 2 / 2 ^ 20 * rV ⌊W⌋ / 2 ^ 37 + 2) = e at *
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_min e0 (show (0 : ℤ) ≤ 2 ^ 31 - 1 by norm_num))
  rw [hn, Int.toNat_natCast]
  have x := abs_le.1 (ex2_near (e := n) (by omega))
  have d := div_bounds (ex2 n * iE ⌊W⌋) (b := 2 ^ 31) (by norm_num)
  have i0 : (0 : ℝ) ≤ iE ⌊W⌋ := by linarith
  have ut : |(u : ℝ)| ≤ |u + p / W| + 0.50001 := by
    have : |p / W| ≤ 0.50001 := by rw [abs_div, abs_of_pos (show 0 < W by linarith), div_le_iff₀ (by linarith)]; exact hp
    have := abs_sub (u + p / W) (p / W); rw [add_sub_cancel_right] at this; linarith
  have t0 := abs_nonneg (u + p / W); have u0 := abs_nonneg (u : ℝ)
  rw [← sq_abs (u + p / W)] at *; rw [← sq_abs (u : ℝ)] at e1
  generalize |u + p / W| = t at *; generalize |(u : ℝ)| = v at *
  have y0 := Nat.cast_nonneg (α := ℝ) (ex2 n)
  push_cast at d
  set T := exp (-(log 2 * n / 2 ^ 26)); set E := exp (-(W * log 2 / 2 ^ 26) * t ^ 2)
  have T0 : 0 < T := exp_pos _
  have T1 : T ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by have := l.1; positivity))
  have E0 : 0 < E := exp_pos _
  have wl : 0.3594 ≤ W * log 2 / 2 ^ 26 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
  refine ⟨Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg _) (by exact_mod_cast i0)) (by norm_num), ?_, ?_⟩
  · have ne : (n : ℝ) ≤ e := by exact_mod_cast hn ▸ min_le_left _ _
    have a : E * (1 - 1.0329e-8 * (2 * t + 4.31)) ≤ T := by
      refine exp_mul_le ?_
      have : log 2 * n ≤ log 2 * (W * t ^ 2 + (2 * t + 4.31)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have b : E * (1 + 0.3594 * t ^ 2) ≤ 1 := exp_neg_le (by positivity) (by nlinarith [sq_nonneg t])
    have c : E * (2 * t + 4.31) ≤ 5.5 := by nlinarith [mul_nonneg E0.le (sq_nonneg (t - 0.5))]
    have k : E - 5.69e-8 ≤ T := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right x.1 i0, mul_le_mul_of_nonneg_left i.1 T0.le, mul_le_mul_of_nonneg_left k (show 0 ≤ invE W by linarith)]
  · have k : T ≤ E + 5.2e-8 := by
      rcases le_total e (2 ^ 31 - 1) with m | m
      · have ne : (n : ℝ) = e := by exact_mod_cast hn ▸ min_eq_left m
        have s : log 2 * (W * t ^ 2 - (t ^ 2 + 3.0001 * t + 1.37)) ≤ log 2 * n := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        have δ0 : 0 ≤ t ^ 2 + 3.0001 * t + 1.37 := by positivity
        have a : T * (1 - 1.0329e-8 * (t ^ 2 + 3.0001 * t + 1.37)) ≤ E := by
          exact exp_mul_le (by nlinarith)
        have b : T * (1 + (0.359 * t ^ 2 - 4e-8)) ≤ 1 := exp_neg_le (by nlinarith [sq_nonneg t]) (by nlinarith [sq_nonneg t, sq_nonneg (t - 1)])
        have c : T * (t ^ 2 + 3.0001 * t + 1.37) ≤ 5 := by nlinarith [mul_nonneg T0.le (sq_nonneg (t - 1.9))]
        nlinarith
      · have ne : (n : ℝ) = 2 ^ 31 - 1 := by exact_mod_cast hn ▸ min_eq_right m
        have : T ≤ exp (-(31 * log 2)) := exp_le_exp.2 (by rw [ne]; nlinarith)
        rw [exp_neg, show 31 * log 2 = log (2 ^ 31) by rw [log_pow]; norm_num, exp_log (by positivity)] at this
        norm_num at this; linarith
    nlinarith [mul_le_mul_of_nonneg_right x.2 i0, mul_le_mul_of_nonneg_left i.2 T0.le, mul_le_mul_of_nonneg_left k (show 0 ≤ invE W by linarith)]
theorem centre_near {V : ℝ} (h : Win (V / 16)) (a : ℝ) : |(a - centre V a * V) / 16| ≤ 0.50001 * (V / 16) := by
  have w1 := h.1; have w2 := h.2
  unfold centre; split_ifs with m
  · have r := rV_near h; have m := abs_lt.1 m
    have f1 := Int.floor_le (V / 16); have f2 := Int.lt_floor_add_one (V / 16); have g1 := Int.floor_le (a / 16); have g2 := Int.lt_floor_add_one (a / 16)
    have d1 := div_bounds (rV ⌊V / 16⌋) (b := 2) two_pos
    have d2 := div_bounds (⌊a / 16⌋ * (rV ⌊V / 16⌋ / 2) + 2 ^ 55) (b := 2 ^ 56) (by norm_num)
    rw [← ctr] at d2; push_cast at d1 d2
    generalize (ctr _ _ : ℝ) = c at *; generalize ((rV ⌊V / 16⌋ / 2 : ℤ) : ℝ) = s at *; generalize (rV ⌊V / 16⌋ : ℝ) = R at *
    generalize (⌊V / 16⌋ : ℝ) = U at *; generalize (⌊a / 16⌋ : ℝ) = b at *
    rw [show (a - c * V) / 16 = a / 16 - c * (V / 16) by ring]
    have m1 : -2 ^ 31 < a / 16 := by linarith
    have m2 : a / 16 < 2 ^ 31 := by linarith
    generalize V / 16 = W at *; generalize a / 16 = A at *
    have W0 : 0 < W := by linarith
    have R0 : 0 ≤ R := by by_contra c; nlinarith [r.2]
    have R1 : R ≤ 4.2e9 := by by_contra c; nlinarith [r.1]
    have s1 : s * W ≤ 2 ^ 56 + 2.1e9 := by nlinarith [mul_le_mul_of_nonneg_right d1.1 W0.le, mul_le_mul_of_nonneg_left f2.le R0, r.1]
    have s2 : 2 ^ 56 - 6e7 ≤ s * W := by nlinarith [mul_le_mul_of_nonneg_right d1.2.le W0.le, mul_le_mul_of_nonneg_left f1 R0, r.2]
    have k : |b * (s * W - 2 ^ 56)| ≤ (2 ^ 31 + 1) * 2.1e9 := (abs_mul ..).trans_le (mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num))
    have k := abs_le.1 k
    rw [abs_le]; constructor
    · nlinarith [mul_le_mul_of_nonneg_right d2.1 W0.le]
    · nlinarith [mul_le_mul_of_nonneg_right d2.2.le W0.le]
  · have V0 : 0 < V := by linarith
    rw [show (a - round (a / V) * V) / 16 = (a / V - round (a / V)) * (V / 16) by field_simp, abs_mul, abs_of_pos (show 0 < V / 16 by linarith)]
    exact mul_le_mul_of_nonneg_right ((abs_sub_round _).trans (by norm_num)) (by linarith)
/-- where the device fails, K vanishes on the support of the mask, so w = 0 -/
theorem far {V a : ℝ} (h : Win (V / 16)) (m : 2 ^ 35 ≤ |a|) {j : ℤ} (j0 : -32 ≤ j) (j1 : j ≤ 31) : bwdAt V a j = 0 := by
  have w1 := h.1; have w2 := h.2; have k := abs_le.1 (centre_near h a)
  have c : 41 ≤ |centre V a| := by
    by_contra c
    have c : |(centre V a : ℝ)| ≤ 40 := by exact_mod_cast (by omega : |centre V a| ≤ 40)
    have c := abs_le.1 c
    rcases le_abs.1 m with m | m <;> nlinarith
  have : ¬ |j + centre V a| ≤ 8 := by rw [abs_le]; rcases le_abs.1 c with c | c <;> omega
  rw [bwdAt, bwd, if_neg (fun z => this (by simp [z])), side, if_neg fun z => this z.2]
end EitherOrderSigning.ManyMessageSet.Tables
#print axioms EitherOrderSigning.ManyMessageSet.Tables.tm_near
#print axioms EitherOrderSigning.ManyMessageSet.Tables.far
