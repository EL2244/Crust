import AllLive.Witness.SharpSumAbel
/-! # The term `T₁` at the six fine cuts, and the normal tails at all cuts -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory ProbabilityTheory MomentMatching
open scoped ENNReal

theorem rising : Rising env1 ∧ Rising env2 ∧ Rising env3 := by decide +kernel
def tail1 := tailAt (3 / 800) 34549414945 80
def tail2 := tailAt (3 / 1600) 24430125593 87
def tail3 := tailAt (1 / 800) 19947114018 87
/-- The bound on `T₁` at the cut `k`, in units of `10^-5`. -/
def level (k : ℕ) : ℕ := if k = 111 then 2690 else if k = 113 then 3270 else if k = 115 then 3945 else if k = 117 then 4725
  else if k = 119 then 5620 else 6630
set_option maxHeartbeats 2000000 in
theorem levels : ∀ i < 6, 3 * abel env1 tail1 1 (111 + 2 * i) * 10 ^ 14 + 3 * abel env2 tail2 2 (111 + 2 * i) * 10 ^ 7 +
    abel env3 tail3 3 (111 + 2 * i) ≤ level (111 + 2 * i) * 10 ^ 28 := by decide +kernel
theorem step_tail {x : ℝ} (x0 : 0 < x) {lam : ℚ} (e : 1 / (800 * x) = lam) {cn n : ℕ} (hn : 2 * lam * n ≤ 3 / 5)
    (hcn : (cn / 10 ^ 12 * 2.50662827463100050243 : ℝ) ^ 2 ≤ 2 * lam) (m : ℕ) :
    γ1.real {ξ | m * (1 / (20 * √x)) < |ξ|} ≤ tailAt lam cn n m / 10 ^ 12 := by
  have s0 : 0 < √x := Real.sqrt_pos.2 x0
  have e' : (1 / (20 * √x)) ^ 2 / 2 = lam := by rw [← e, div_pow, mul_pow, Real.sq_sqrt x0.le]; field_simp; norm_num
  refine tailAt_le (by positivity) e' hn ?_ m
  have : (cn / 10 ^ 12 * 2.50662827463100050243 : ℝ) ≤ 1 / (20 * √x) := abs_le_of_sq_le_sq' (by linarith) (by positivity) |>.2
  have p := sqrt_two_pi
  rw [← div_le_iff₀' (by norm_num), le_div_iff₀ (by linarith [p.1])]
  exact (mul_le_mul_of_nonneg_left p.2 (by positivity)).trans this
theorem T1_le {i : ℕ} (hi : i < 6) : T1 3 sharpX (√3 * ((111 + 2 * i : ℕ) / 20)) ≤ .ofReal (level (111 + 2 * i) / 10 ^ 5) := by
  have s3 : (0 : ℝ) < √3 := by positivity
  have y : √3 * (((111 + 2 * i : ℕ) : ℝ) / 20) / √((3 : ℕ) : ℝ) = (111 + 2 * i : ℕ) / 20 := by
    rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ s3.ne']
  have k : 111 + 2 * i ≤ 198 := by omega
  have a1 := abel_le rising.1 (ρ := √(((1 : ℕ) : ℝ) / (3 : ℕ))) (by positivity) (tl := tail1)
    (step_tail (by positivity) (by norm_num) (by norm_num) (by norm_num)) 1 k
  have a2 := abel_le rising.2.1 (ρ := √(((2 : ℕ) : ℝ) / (3 : ℕ))) (by positivity) (tl := tail2)
    (step_tail (by positivity) (by norm_num) (by norm_num) (by norm_num)) 2 k
  have a3 := abel_le rising.2.2 (ρ := √(((3 : ℕ) : ℝ) / (3 : ℕ))) (by positivity) (tl := tail3)
    (step_tail (by positivity) (by norm_num) (by norm_num) (by norm_num)) 3 k
  have l := (Nat.cast_le (α := ℝ)).2 (levels i hi)
  generalize abel env1 tail1 1 _ = A at a1 l; generalize abel env2 tail2 2 _ = B at a2 l; generalize abel env3 tail3 3 _ = D at a3 l
  generalize level _ = t at l ⊢
  unfold T1
  rw [y, show Icc 1 3 = {1, 2, 3} from rfl, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  refine (add_le_add (mul_le_mul_right a1 _) (add_le_add (mul_le_mul_right a2 _) (mul_le_mul_right a3 _))).trans ?_
  simp only [← ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast at l ⊢
  norm_num [Nat.choose] at l ⊢; linarith
/-- Mills' bound. -/
theorem mills {y : ℝ} (y0 : 0 < y) : γ1 (Set.Ioi y) ≤ .ofReal (0.4 * Real.exp (-y ^ 2 / 2) / y) := by
  have a := step_stein y 1
  simp only [mul_one, Polynomial.derivative_one, sub_zero, Polynomial.eval_X, Polynomial.eval_one] at a
  have i : Integrable (fun θ => stepAt y θ * θ) γ1 := integrable_step y (by simpa using integrable_pow 1)
  have b : ∫ θ, (Set.Ioi y).indicator (fun _ => y) θ ∂γ1 ≤ ∫ θ, stepAt y θ * θ ∂γ1 :=
    integral_mono ((integrable_const y).indicator measurableSet_Ioi) i fun θ => by
      by_cases c : y < θ
      · simp [stepAt, c, c.le]
      · simp only [Set.indicator, Set.mem_Ioi, c, if_false, stepAt]; split_ifs with d <;> linarith
  rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, a] at b
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ y0).2 (b.trans (pdf_le y)))
/-- Bounds on `10^30 e^(-3 k² / 800)` at the fine cuts. -/
def weightAt (k : ℕ) : ℕ := if k = 111 then 8590328247 else if k = 113 then 1601013631 else if k = 115 then 289568600
  else if k = 117 then 50825197 else if k = 119 then 8657208 else 1431027
theorem weights_ok : ∀ i < 6, ((gaussTab (2 ^ 128) (3 / 800) 24 122).getD (111 + 2 * i) 0).2 * 10 ^ 30 ≤ weightAt (111 + 2 * i) * 2 ^ 128 := by
  decide +kernel
theorem exp_cut {i : ℕ} (hi : i < 6) : Real.exp (-(3 / 800) * ((111 + 2 * i : ℕ) : ℝ) ^ 2) ≤ weightAt (111 + 2 * i) / 10 ^ 30 := by
  have a := (gaussTab_encl (S := 2 ^ 128) (by norm_num) (lam := 3 / 800) (by norm_num [abs_le]) (t := 24) (n := 122)
    (k := 111 + 2 * i) (by norm_num) (by omega)).2
  have b := (Nat.cast_le (α := ℝ)).2 (weights_ok i hi)
  rw [le_div_iff₀ (by norm_num)]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at b
  rw [Nat.cast_pow, Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at a
  nlinarith
/-- The tail at the cut `k`, from a bound `w` on its weight. -/
theorem tail_cut {k : ℕ} (k0 : 0 < k) {w : ℝ} (h : Real.exp (-(3 / 800) * (k : ℝ) ^ 2) ≤ w) :
    γ1 (Set.Ioi (√3 * (k / 20))) ≤ .ofReal (0.4 * w / (1.732 * (k / 20))) := by
  have s : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have k' : (0 : ℝ) < k := by exact_mod_cast k0
  refine (mills (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_pow, Real.sq_sqrt (by norm_num), show -(3 * ((k : ℝ) / 20) ^ 2) / 2 = -(3 / 800) * k ^ 2 by ring]
  have w0 := (Real.exp_pos _).le.trans h
  gcongr
theorem tail_far (j : ℕ) : γ1 (Set.Ioi (sharpX.y (j + 5))) ≤ .ofReal (0.4 * (1431027 / 10 ^ 30) / (1.732 * (121 / 20)) * (1 / 2) ^ j) := by
  have c : cut (j + 5) = 121 + 12 * j := by unfold cut; split_ifs <;> omega
  have e := exp_cut (i := 5) (by norm_num)
  have h : Real.exp (-(3 / 800) * ((121 + 12 * j : ℕ) : ℝ) ^ 2) ≤ 1431027 / 10 ^ 30 * (1 / 2) ^ j := by
    have half : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have j0 : (0 : ℝ) ≤ j := by positivity
    calc _ ≤ Real.exp (-(3 / 800) * ((111 + 2 * 5 : ℕ) : ℝ) ^ 2) * Real.exp (-1) ^ j := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_; push_cast; nlinarith
      _ ≤ _ := mul_le_mul (e.trans_eq (by norm_num [weightAt])) (pow_le_pow_left₀ (Real.exp_pos _).le half j) (by positivity) (by norm_num)
  show γ1 (Set.Ioi (√3 * ((cut (j + 5) : ℝ) / 20))) ≤ _
  rw [c]
  refine (tail_cut (by omega) h).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc, mul_div_right_comm]
  have : (121 : ℝ) ≤ (121 + 12 * j : ℕ) := by exact_mod_cast Nat.le_add_right ..
  gcongr
end AllLive.Witness
