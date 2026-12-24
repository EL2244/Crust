import RoomLocal.Proof.LiftMix
import Common.Ladder.Proof.Gaussians
/-! # The moment of the nine classes at the width 6 -/
noncomputable section
namespace RoomLocal.Proof
open Classical Common Common.Gauss Common.Ladder Finset Real
open scoped ENNReal

/-- Poisson summation with its first two terms kept. -/
theorem theta_cos {s : ℝ} (hs : 0 < s) (u : ℝ) : |theta s u - s * √(2 * π) * (1 + 2 * exp (-2 * π ^ 2 * s ^ 2) * cos (2 * π * u))| ≤
    s * √(2 * π) * (delta s - 2 * exp (-2 * π ^ 2 * s ^ 2)) := by
  set F : ℤ → ℂ := fun n => Complex.exp (-π * ((2 * π * s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * u) * n) with hF
  have e (n : ℤ) : F n = (exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) : ℝ) * Complex.exp ((2 * π * u * n : ℝ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; simp only [F]; congr 1; push_cast; ring
  have hn (n : ℤ) : ‖F n‖ = exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) := by
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  have hg := summable_delta hs
  have h1 (n : ℕ) : ‖F ((n : ℤ) + 1)‖ = exp (-2 * π ^ 2 * s ^ 2 * ((n : ℝ) + 1) ^ 2) := by rw [hn]; push_cast; rfl
  have h2 (n : ℕ) : ‖F (-((n : ℤ) + 1))‖ = exp (-2 * π ^ 2 * s ^ 2 * ((n : ℝ) + 1) ^ 2) := by rw [hn]; push_cast; rw [neg_sq]
  have s1 : Summable fun n : ℕ => F ((n : ℤ) + 1) := .of_norm (by simpa only [h1] using hg)
  have s2 : Summable fun n : ℕ => F (-((n : ℤ) + 1)) := .of_norm (by simpa only [h2] using hg)
  have g1 := (summable_nat_add_iff 1).2 hg
  have b1 := tsum_of_norm_bounded (f := fun n : ℕ => F (((n + 1 : ℕ) : ℤ) + 1)) g1.hasSum fun n => (h1 (n + 1)).le
  have b2 := tsum_of_norm_bounded (f := fun n : ℕ => F (-(((n + 1 : ℕ) : ℤ) + 1))) g1.hasSum fun n => (h2 (n + 1)).le
  have two : F (((0 : ℕ) : ℤ) + 1) + F (-(((0 : ℕ) : ℤ) + 1)) = (2 * exp (-2 * π ^ 2 * s ^ 2) * cos (2 * π * u) : ℝ) := by
    rw [e, e]; push_cast; rw [Complex.cos]; simp; ring
  have d : delta s - 2 * exp (-2 * π ^ 2 * s ^ 2) = 2 * ∑' n : ℕ, exp (-2 * π ^ 2 * s ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    rw [delta, hg.tsum_eq_zero_add]; simp; ring
  have hc : 0 < s * √(2 * π) := by positivity
  have all : ((theta s u - s * √(2 * π) * (1 + 2 * exp (-2 * π ^ 2 * s ^ 2) * cos (2 * π * u)) : ℝ) : ℂ) = ((s * √(2 * π) : ℝ) : ℂ) *
      (∑' n : ℕ, F (((n + 1 : ℕ) : ℤ) + 1) + ∑' n : ℕ, F (-(((n + 1 : ℕ) : ℤ) + 1))) := by
    rw [Complex.ofReal_sub, theta_poisson hs u, Complex.ofReal_mul (s * _), Complex.ofReal_add, ← two, ← mul_sub]
    congr 1
    change ∑' n, F n - _ = _
    rw [tsum_of_add_one_of_neg_add_one s1 s2, s1.tsum_eq_zero_add, s2.tsum_eq_zero_add, show F 0 = 1 by simp [F], Complex.ofReal_one]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, all, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, d]
  exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (by linarith)) hc.le
/-- Cosines at nine evenly spaced angles sum to zero. -/
theorem cos_sum (φ : ℝ) {k : ℕ} (k0 : 0 < k) (k9 : k < 9) : ∑ r : Fin 9, cos (k * (φ - 2 * π * r.val / 9)) = 0 := by
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  have k9' : (k : ℝ) < 9 := by exact_mod_cast k9
  have s : sin (k * π / 9) ≠ 0 := (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero s) ?_
  have t := sum_range_sub' (fun r : ℕ => sin (k * φ + k * π / 9 - r * (2 * π * k / 9))) 9
  rw [show k * φ + k * π / 9 - (9 : ℕ) * (2 * π * k / 9) = k * φ + k * π / 9 - (0 : ℕ) * (2 * π * k / 9) - k * (2 * π) by push_cast; ring,
    sin_sub_nat_mul_two_pi, sub_self] at t
  rw [mul_zero, mul_sum, Fin.sum_univ_eq_sum_range (fun r => 2 * sin (k * π / 9) * cos (k * (φ - 2 * π * r / 9))), ← t]
  refine sum_congr rfl fun r _ => ?_
  rw [sin_sub_sin]; congr 2 <;> push_cast <;> ring_nf
theorem cos_means (φ x : ℝ) : let y := fun r : Fin 9 => x * cos (φ - 2 * π * r.val / 9)
    ∑ r, (1 + y r + y r ^ 2 / 2 + y r ^ 3 / 6) = 9 * (1 + x ^ 2 / 4) ∧ ∑ r, y r ^ 2 = 9 * (x ^ 2 / 2) := by
  have c1 := cos_sum φ (k := 1) (by norm_num) (by norm_num)
  have c2 := cos_sum φ (k := 2) (by norm_num) (by norm_num)
  have c3 := cos_sum φ (k := 3) (by norm_num) (by norm_num)
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, cos_two_mul, cos_three_mul, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at c1 c2 c3
  simp only [sum_add_distrib, mul_pow, ← mul_sum, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, c1]
  rw [c1] at c3
  rw [show ∑ r : Fin 9, cos (φ - 2 * π * r.val / 9) ^ 2 = 9 / 2 by linarith, show ∑ r : Fin 9, cos (φ - 2 * π * r.val / 9) ^ 3 = 0 by linarith]
  constructor <;> push_cast <;> ring
/-- The size of the first term. -/
def κ : ℝ := exp (-2 * π ^ 2 * (6 / 9) ^ 2)
theorem κ_mem : 1.548e-4 ≤ κ ∧ κ ≤ 1.5495e-4 := by
  have p1 := pi_gt_d6; have p2 := pi_lt_d6
  have b := abs_le.1 (exp_bound (x := 0.773) (by norm_num [abs_of_pos]) (n := 10) (by norm_num))
  have b' := abs_le.1 (exp_bound (x := 0.7729) (by norm_num [abs_of_pos]) (n := 10) (by norm_num))
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at b b'
  norm_num [abs_of_pos] at b b'
  have e8 : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
  have lo := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 8
  have hi := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 8
  constructor
  · refine le_trans ?_ (exp_le_exp.2 (show -(8 + 0.773) ≤ _ by nlinarith))
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _), exp_add, e8]
    exact (mul_le_mul hi (show exp 0.773 ≤ 2.1664 by linarith [b.2]) (exp_pos _).le (by positivity)).trans (by norm_num)
  · refine le_trans (exp_le_exp.2 (show _ ≤ -(8 + 0.7729) by nlinarith)) ?_
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num), exp_add, e8]
    exact le_trans (by norm_num) (mul_le_mul lo (show 2.1659 ≤ exp 0.7729 by linarith [b'.1]) (by norm_num) (by positivity))
/-- Nine times the mass of a class is `1 + 2 κ cos`, up to `10⁻¹²`. -/
theorem class_cos (c : ℝ) (r : Fin 9) : ∃ t : ℝ, 9 * classMass 9 (gauss 6 c) r.val = .ofReal t ∧
    |t - (1 + 2 * κ * cos (2 * π * c / 9 - 2 * π * r.val / 9))| ≤ 1e-12 := by
  have t0 := theta_pos (s := 6) (by norm_num) c
  refine ⟨9 * (theta (6 / 9) ((c - r.val) / 9) / theta 6 c), ?_, ?_⟩
  · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact congrArg _ (by simpa [classMass] using tsum_gauss_class (s := 6) (by norm_num) c (m := 9) (by norm_num) r.val)
  obtain ⟨k1, k2⟩ := κ_mem
  have a := abs_le.1 (theta_cos (s := 6 / 9) (by norm_num) ((c - r.val) / 9))
  have b := theta_mem (a := 3) (s := 6) (by norm_num) (by norm_num) c
  have d := delta_le_two (s := 6 / 9) (by norm_num)
  have d3 : delta 3 ≤ 1e-14 := delta_three_le.trans ((rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ -((50 : ℕ) : ℝ) by norm_num)).trans (by
    rw [rpow_neg zero_le_two, rpow_natCast]; norm_num))
  have d0 := delta_nonneg 3
  rw [show 2 * π * ((c - r.val) / 9) = 2 * π * c / 9 - 2 * π * r.val / 9 by ring] at a
  change _ ≤ 2 * κ + 2 * (κ ^ 4 * (1 - κ)⁻¹) at d
  change _ ≤ _ - _ * (1 + 2 * κ * _) ∧ _ - _ * (1 + 2 * κ * _) ≤ _ * (_ - 2 * κ) at a
  have k4 : κ ^ 4 * (1 - κ)⁻¹ ≤ 1e-15 := (mul_le_mul (pow_le_pow_left₀ (by linarith) k2 4)
    (show _ ≤ 1.01 by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith) (inv_nonneg.2 (by linarith)) (by positivity)).trans (by norm_num)
  have w := abs_le.1 (abs_cos_le_one (2 * π * c / 9 - 2 * π * r.val / 9))
  generalize cos _ = w' at a w ⊢
  have s0 : 0 < √(2 * π) := by positivity
  generalize √(2 * π) = s at a b s0
  have y : 0.9 ≤ 1 + 2 * κ * w' ∧ 1 + 2 * κ * w' ≤ 1.1 := by constructor <;> nlinarith
  generalize 1 + 2 * κ * w' = y' at a y ⊢
  have a1 : 6 * s * (y' - 2e-15) ≤ 9 * theta (6 / 9) ((c - r.val) / 9) := by
    have := a.1; change -(_ * (_ - 2 * κ)) ≤ _ at this; nlinarith
  have a2 : 9 * theta (6 / 9) ((c - r.val) / 9) ≤ 6 * s * (y' + 2e-15) := by nlinarith [a.2]
  have b1 : 6 * s * (1 - 1e-14) ≤ theta 6 c := by nlinarith [b.1]
  have b2 : theta 6 c ≤ 6 * s * (1 + 1e-14) := by nlinarith [b.2]
  rw [← mul_div_assoc, abs_le, le_sub_iff_add_le, le_div_iff₀ t0, sub_le_iff_le_add, div_le_iff₀ t0]
  constructor <;> nlinarith
theorem cubic_near {y : ℝ} (h : |y| ≤ 1) : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ exp y ∧ exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + 5 / 96 * y ^ 4 := by
  have a := (abs_le.1 (exp_bound h (n := 4) (by norm_num))).2
  have b := (abs_le.1 (exp_bound h (n := 6) (by norm_num))).1
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial, Even.pow_abs (by decide : Even 4), Even.pow_abs (by decide : Even 6)] at a b
  norm_num at a b
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have y4 : 0 ≤ y ^ 4 := by positivity
  have : y ^ 2 ≤ 1 := by nlinarith
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h1 y4, mul_le_mul_of_nonneg_left this y4], by linarith⟩
/-- The moment of order 1,116 at the width 6, at each centre. -/
theorem moment_mem (c : ℝ) : .ofReal (exp 0.029) ≤ moment 6 c 1116 ∧ moment 6 c 1116 ≤ .ofReal (exp 0.03029) := by
  choose t e near using class_cos c
  obtain ⟨k1, k2⟩ := κ_mem
  obtain ⟨s3, s2⟩ := cos_means (2 * π * c / 9) (2232 * κ)
  set y := fun r : Fin 9 => 2232 * κ * cos (2 * π * c / 9 - 2 * π * r.val / 9)
  have y1 (r : Fin 9) : |y r| ≤ 2232 * κ := by
    rw [abs_mul, abs_of_pos (by linarith)]; exact mul_le_of_le_one_right (by linarith) (abs_cos_le_one _)
  have d (r : Fin 9) : |1116 * (t r - 1) - y r| ≤ 2e-9 := by
    have := abs_le.1 (near r); rw [abs_le]; simp only [y]; constructor <;> linarith
  have t1 (r : Fin 9) : |t r - 1| ≤ 3.2e-4 := by
    have := abs_le.1 (d r); have := abs_le.1 (y1 r); rw [abs_le]; constructor <;> linarith
  have t0 (r : Fin 9) : 0 < t r := by linarith [(abs_le.1 (t1 r)).1]
  have m : moment 6 c 1116 = .ofReal ((∑ r, exp (log (t r) * 1116)) / 9) := by
    simp only [moment, e, ENNReal.ofReal_rpow_of_pos (t0 _), rpow_def_of_pos (t0 _)]
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le, ENNReal.ofReal_ofNat]
  have cub (r : Fin 9) := cubic_near ((y1 r).trans (show _ ≤ 1 by linarith))
  have x2 : 0.11937 ≤ (2232 * κ) ^ 2 ∧ (2232 * κ) ^ 2 ≤ 0.119612 := by constructor <;> nlinarith
  rw [m]
  constructor <;> refine ENNReal.ofReal_le_ofReal ?_
  · have l (r : Fin 9) : exp (-1.2e-4) * (1 + y r + y r ^ 2 / 2 + y r ^ 3 / 6) ≤ exp (log (t r) * 1116) := by
      refine (mul_le_mul_of_nonneg_left (cub r).1 (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      have a := one_sub_inv_le_log_of_pos (t0 r)
      obtain ⟨b1, b2⟩ := abs_le.1 (t1 r)
      have : t r - 1 - 1.03e-7 ≤ 1 - (t r)⁻¹ := by
        rw [le_sub_comm, inv_le_iff_one_le_mul₀ (t0 r)]; nlinarith
      linarith [(abs_le.1 (d r)).1]
    have := sum_le_sum fun r (_ : r ∈ univ) => l r
    rw [← mul_sum, s3] at this
    have a := (cubic_near (y := 0.029) (by norm_num [abs_of_pos])).2
    have b := add_one_le_exp (-1.2e-4)
    rw [le_div_iff₀ (by norm_num)]; nlinarith [x2.1]
  · have l (r : Fin 9) : exp (log (t r) * 1116) ≤ exp 2e-9 * (1 + y r + y r ^ 2 / 2 + y r ^ 3 / 6 + 5 / 96 * 0.119612 * y r ^ 2) := by
      have : y r ^ 2 ≤ 0.119612 := (sq_le_sq' (abs_le.1 (y1 r)).1 (abs_le.1 (y1 r)).2).trans x2.2
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((cub r).2.trans (by nlinarith [sq_nonneg (y r)])) (exp_pos _).le)
      rw [← exp_add, exp_le_exp]
      linarith [log_le_sub_one_of_pos (t0 r), (abs_le.1 (d r)).2]
    have := sum_le_sum fun r (_ : r ∈ univ) => l r
    rw [← mul_sum, sum_add_distrib, s3, ← mul_sum, s2] at this
    rw [div_le_iff₀ (by norm_num), show (0.03029 : ℝ) = 2e-9 + (0.03029 - 2e-9) by ring, exp_add]
    have b := add_one_le_exp (0.03029 - 2e-9)
    nlinarith [x2.2, exp_pos 2e-9]
/-- The loss in closed form. -/
theorem loss_eq (x : ℝ) : (ENNReal.ofReal (exp x) ^ 2816) ^ (1 / 1116 : ℝ) * (1 / 2 ^ 128) ^ (1 - 1 / 1116 : ℝ) =
    2 ^ ((2816 * x / log 2 + 128) / 1116) / 2 ^ 128 := by
  have l := (log_pos one_lt_two).ne'
  have e : ENNReal.ofReal (exp x) = 2 ^ (x / log 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos, rpow_def_of_pos two_pos, mul_div_cancel₀ _ l]
  rw [e, one_div (2 ^ 128 : ℝ≥0∞), div_eq_mul_inv _ (2 ^ 128 : ℝ≥0∞), ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_neg,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
    ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
  congr 1; push_cast; ring
theorem liftSize : LiftSize := by
  have k : K 6 1116 ≤ ENNReal.ofReal (exp 0.03029) ^ 2816 := pow_le_pow_left' (iSup_le fun c => (moment_mem c).2) _
  refine (mul_le_mul_left (ENNReal.rpow_le_rpow k (by norm_num)) _).trans ((loss_eq _).trans_le
    (ENNReal.div_le_div_right (ENNReal.rpow_le_rpow_of_exponent_le one_le_two ?_) _))
  rw [div_le_iff₀ (by norm_num), ← le_sub_iff_add_le, div_le_iff₀ (log_pos one_lt_two)]
  linarith [log_two_gt_d9]
end RoomLocal.Proof
