import MoulinCores.Proof.Table.Moments

/-! # The far end and the lack, by Chernoff's bounds -/
noncomputable section
namespace MoulinCores
open Common Common.Gauss Finset Real Classical
open scoped ENNReal

theorem bits_eq_exp (x : ℝ) : bits x = exp (-(x * log 2)) := by
  rw [bits, rpow_def_of_pos two_pos]; congr 1; ring
theorem bits_pos (x : ℝ) : 0 < bits x := rpow_pos_of_pos two_pos _
theorem bits_natCast (n : ℕ) : bits n = 1 / 2 ^ n := by rw [bits, rpow_neg zero_le_two, rpow_natCast, one_div]
theorem bits_sixteen : bits 16 = 1 / 65536 := by have := bits_natCast 16; norm_num at this ⊢; exact this
theorem exp_le_bits {x y : ℝ} (hx : 0 ≤ x) (h : y ≤ -(x * 0.6931471808)) : exp y ≤ bits x := by
  rw [bits_eq_exp]; exact exp_le_exp.2 (h.trans (by nlinarith [log_two_lt_d9]))
theorem bits_le_exp {x y : ℝ} (hx : 0 ≤ x) (h : -(x * 0.6931471803) ≤ y) : bits x ≤ exp y := by
  rw [bits_eq_exp]; exact exp_le_exp.2 (le_trans (by nlinarith [log_two_gt_d9]) h)

/-- The chance of the far end. -/
theorem far_le {k : ℕ} (hk : Scale k) {ν : Vec 5 ℤ} (h : ShortShift ν) :
    table.toOuterMeasure {x | logRatio k ν x < -farEnd k} ≤ .ofReal (bits 167) := by
  have hl : (0 : ℝ) ≤ 111 * k / 32 := by positivity
  have m := table_mgf hk h (s := -(111 * k / 32)) (by nlinarith)
  have c := chernoff table (fun x => -logRatio k ν x) (T := farEnd k) hl (by simpa only [mul_neg, neg_mul] using m)
  rw [← mean_ind]
  refine (mean_ind_mono _ fun x _ hx => by linarith).trans (c.trans (ENNReal.ofReal_le_ofReal (exp_le_bits (by norm_num) ?_)))
  rcases hk with rfl | rfl | rfl <;> norm_num [spread, farEnd, circle, level, stepSize, bits_sixteen]

theorem farEnd_nonneg {k : ℕ} (hk : Scale k) : 0 ≤ farEnd k := by
  rcases hk with rfl | rfl | rfl <;> norm_num [farEnd, circle, level, stepSize, bits_sixteen]

/-- The part of an exponential above a level lies under a steeper exponential. -/
theorem exp_sub_exp_le {u : ℝ} (hu : 0 < u) (θ a : ℝ) : exp θ - exp a ≤ exp (-1 - u * a) / u * exp ((u + 1) * θ) := by
  have h1 := add_one_le_exp (a - θ)
  have h2 := add_one_le_exp (u * (θ - a) - 1)
  have e1 : exp a = exp θ * exp (a - θ) := by rw [← exp_add]; congr 1; ring
  have e2 : exp (-1 - u * a) * exp ((u + 1) * θ) = exp θ * exp (u * (θ - a) - 1) := by rw [← exp_add, ← exp_add]; congr 1; ring
  rw [div_mul_eq_mul_div, e2, le_div_iff₀ hu, e1]
  have := exp_pos θ
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_pos this hu).le, mul_le_mul_of_nonneg_left h2 this.le]

theorem lack_numbers {u a b : ℝ} (hu : 666 ≤ u) (ha : a ≤ 5.75 - 47.6193) (hb : b ≤ -0.78 - 47.6193) :
    exp a / u + exp b + bits 167 ≤ bits 68.7 := by
  have e := exp_le_bits (x := 68.7) (y := -47.6193) (by norm_num) (by norm_num)
  have p := exp_pos (-47.6193 : ℝ)
  have h1 : exp a ≤ 315 * exp (-47.6193) := by
    have q := quadratic_le_exp_of_nonneg (x := 0.25) (by norm_num)
    have s : exp 5.75 * exp 0.25 = exp 1 ^ 6 := by rw [← exp_add, ← Real.exp_nat_mul]; norm_num
    have t : exp 1 ^ 6 ≤ 2.7182818286 ^ 6 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 6
    have : exp (5.75 : ℝ) ≤ 315 := by nlinarith [exp_pos (5.75 : ℝ)]
    calc exp a ≤ exp (5.75 + -47.6193) := exp_le_exp.2 (by linarith)
      _ ≤ _ := by rw [exp_add]; gcongr
  have small {x y c : ℝ} (hx : 0 ≤ x) (hc : 1 ≤ c * (1 + x + x ^ 2 / 2)) (c0 : 0 ≤ c) (hy : y ≤ -x - 47.6193) :
      exp y ≤ c * exp (-47.6193) := by
    have q := quadratic_le_exp_of_nonneg hx
    have : exp (-x) ≤ c := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]; nlinarith
    calc exp y ≤ exp (-x + -47.6193) := exp_le_exp.2 (by linarith)
      _ ≤ _ := by rw [exp_add]; gcongr
  have h2 := small (x := 0.78) (c := 0.48) (by norm_num) (by norm_num) (by norm_num) hb
  have h3 := (bits_le_exp (x := 167) (y := -10 - 47.6193) (by norm_num) (by norm_num)).trans
    (small (x := 10) (c := 0.02) (by norm_num) (by norm_num) (by norm_num) le_rfl)
  have h4 : exp a / u ≤ 0.48 * exp (-47.6193) := by rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- The lack. -/
theorem lack_le {k : ℕ} (hk : Scale k) {ν : Vec 5 ℤ} (h : ShortShift ν) : lack k ν ≤ .ofReal (bits 68.7) := by
  set u : ℝ := 25 * k / 12 with hu
  set s : ℝ := 56 * k / 25 with hs
  have u0 : 666 ≤ u := by rcases hk with rfl | rfl | rfl <;> norm_num [hu]
  have s0 : 0 ≤ s := by positivity
  set a := level k - bits 16 with ha
  have m1 := table_mgf hk h (s := u + 1) (by nlinarith)
  have m2 := table_mgf hk h (s := s + 1) (by nlinarith)
  have c1 : 0 ≤ exp (-1 - u * a) / u := by positivity
  calc lack k ν ≤ mean table fun x => .ofReal (exp (-1 - u * a) / u) * .ofReal (exp ((u + 1) * logRatio k ν x)) +
        .ofReal (exp (-(s * topEnd k))) * .ofReal (exp ((s + 1) * logRatio k ν x)) + ind (logRatio k ν x < -farEnd k) := by
        refine mean_mono _ fun x _ => ?_
        rw [add_assoc, ← ENNReal.ofReal_mul c1, ← ENNReal.ofReal_mul (exp_pos _).le]
        refine add_le_add (ENNReal.ofReal_le_ofReal (exp_sub_exp_le (by linarith) _ _)) ?_
        split_ifs with hx
        · exact zero_le
        · by_cases hf : logRatio k ν x < -farEnd k
          · rw [ind_pos hf]
            exact le_add_left (ENNReal.ofReal_le_one.2 (exp_le_one_iff.2 (by linarith [farEnd_nonneg hk])))
          · have : topEnd k < logRatio k ν x := not_le.1 fun e => hx ⟨not_lt.1 hf, e⟩
            refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
            rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
    _ ≤ .ofReal (exp (-1 - u * a) / u) * .ofReal (exp ((u + 1) * (u + 1 - 1) * spread k)) +
        .ofReal (exp (-(s * topEnd k))) * .ofReal (exp ((s + 1) * (s + 1 - 1) * spread k)) + .ofReal (bits 167) := by
        rw [mean_add, mean_add, mean_mul, mean_mul, mean_ind]
        gcongr
        exact far_le hk h
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul c1, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (bits_pos _).le, div_mul_eq_mul_div, ← exp_add, ← exp_add]
        refine ENNReal.ofReal_le_ofReal (lack_numbers u0 ?_ ?_) <;>
        rcases hk with rfl | rfl | rfl <;> norm_num [hu, hs, ha, spread, topEnd, circle, level, stepSize, bits_sixteen]

end MoulinCores
