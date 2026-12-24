import Graupel.Adaptive.Keygen.Proof.Back.Rounds.Curve
open Common.Gauss Common.Hop.Key Graupel.Rejection
/-! # The way back: from the Gaussian on the grid to the Gaussian on a coset

For a weight of small curvature, the mean on the grid within 31 is at most 1 + 5e-7 times the mean on a coset within 52. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Round
open Classical Real Function Common
open Graupel.Proof.Gamma (grid dev rho_dev one_le_dev theta_le theta_ge tsum_rho tsum_kept kept inner kept_nonneg avg_scale avg_on
  avg_each avg_each_map normal_eq)
open scoped ENNReal
variable {f : ℝ → ℝ} {K s u c t₀ a : ℝ} {bits : ℕ}

theorem above (hK : 0 ≤ K) (hs : 1 ≤ s) (hf : ∀ t, rho 2 t * f t ≤ K * rho s (t - u)) :
    avg (grid bits) (fun t => .ofReal (f t)) ≤ .ofReal (K * (s * (1 + 1 / 2 ^ 27) / (2 * (1 - 1 / 2 ^ 27)))) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 2 ^ bits := ⟨_, rfl⟩
  have D1 : 1 ≤ D := hD ▸ one_le_pow₀ one_le_two
  have D0 : 0 < D := by linarith
  have θ := theta_pos (s := 2 * D) (by positivity) 0
  have k : 0 ≤ K / theta (2 * D) 0 := by positivity
  have r (s x y : ℝ) : rho (s * D) (x - y * D) = rho s (x / D - y) := by rw [rho, rho]; congr 1; field_simp
  rw [grid, avg_map, ← hD]
  have term (z : ℤ) : gauss (2 * D) 0 z * .ofReal (f (z / D)) ≤ .ofReal (K / theta (2 * D) 0) * .ofReal (rho (s * D) (z - u * D)) := by
    rw [gauss_apply (by positivity), ← ENNReal.ofReal_mul (div_nonneg (rho_pos ..).le θ.le), ← ENNReal.ofReal_mul k, r,
      div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_of_eq_of_le ?_ (hf _)) θ.le)
    have := r 2 z 0
    rw [zero_mul, sub_zero (_ / D)] at this; rw [this]
  refine (ENNReal.tsum_le_tsum term).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_rho (by positivity), ← ENNReal.ofReal_mul k]
  have p : 0 < √(2 * π) := by positivity
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul (div_le_div_of_nonneg_left hK (by positivity) (theta_ge (by linarith) 0))
    (theta_le (by nlinarith) _) (theta_pos (by positivity) _).le (by positivity)).trans_eq ?_)
  field_simp
/-- The mean on the coset within 52. -/
def onCoset (a : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ := avg (gauss 2 a) fun z => if |z - a| ≤ 52 then .ofReal (f (z - a)) else 0
theorem below (hc : 0 ≤ c) (hs : 1 ≤ s) (h2 : s ≤ 2) (h₀ : |t₀| ≤ 37)
    (hf : ∀ t, |t - t₀| ≤ 15 → c * rho s (t - t₀) ≤ rho 2 t * f t) :
    .ofReal (c * (s * (1 - 1 / 2 ^ 26) / (2 * (1 + 1 / 2 ^ 27)))) ≤ onCoset a f := by
  have θ := theta_pos two_pos a
  have k : 0 ≤ c / theta 2 a := by positivity
  have term (z : ℤ) : .ofReal (c / theta 2 a) * .ofReal (kept s (a + t₀) 15 z) ≤
      gauss 2 a z * if |z - a| ≤ 52 then .ofReal (f (z - a)) else 0 := by
    unfold kept; split_ifs with h h'
    · rw [gauss_apply two_ne_zero, ← ENNReal.ofReal_mul k, ← ENNReal.ofReal_mul (div_nonneg (rho_pos ..).le θ.le),
        div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_sub]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hf _ (by rwa [sub_sub])) θ.le)
    · exact absurd (abs_le.2 ⟨by linarith [(abs_le.1 h).1, (abs_le.1 h₀).1], by linarith [(abs_le.1 h).2, (abs_le.1 h₀).2]⟩) h'
    all_goals simp
  refine le_trans ?_ (ENNReal.tsum_le_tsum term)
  rw [ENNReal.tsum_mul_left, tsum_kept (by linarith), ← ENNReal.ofReal_mul k]
  have p : 0 < √(2 * π) := by positivity
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (mul_le_mul (div_le_div_of_nonneg_left hc θ (theta_le one_le_two a))
    (IdealKeygen.Cut.inner_ge hs (by linarith) _) (by positivity) k))
  field_simp
theorem single (z : ℤ) (h : |z - a| ≤ 52) (hc : 0 ≤ c) (hf : c ≤ rho 2 (z - a) * f (z - a)) :
    .ofReal (c / (2 * √(2 * π) * (1 + 1 / 2 ^ 27))) ≤ onCoset a f := by
  have θ := theta_pos two_pos a
  refine le_trans ?_ (ENNReal.le_tsum z)
  dsimp only
  rw [if_pos h, gauss_apply two_ne_zero, ← ENNReal.ofReal_mul (div_nonneg (rho_pos ..).le θ.le), div_mul_eq_mul_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div₀ (hc.trans hf) hf θ (theta_le one_le_two a))
theorem line (h : Between f 0.13 1.7e-8) (hb : 40 ≤ bits) (a : ℝ) :
    avg (grid bits) (fun t => if |t| ≤ 31 then .ofReal (f t) else 0) ≤ .ofReal (1 + 5e-7) * onCoset a f := by
  obtain ⟨t₀, G, m, h₀, m0, m1, two, cases⟩ := h.peak (n := 2 ^ bits) (by positivity)
  obtain ⟨c, hc⟩ : ∃ c, c = rho 2 t₀ * f t₀ := ⟨_, rfl⟩
  have c0 : 0 ≤ c := hc ▸ mul_nonneg (rho_pos ..).le (h _ (h₀.trans (by norm_num))).1
  rw [← hc] at two cases
  have up {K s u : ℝ} (hK : 0 ≤ K) (hs : 1 ≤ s) (hf : ∀ t, |t| ≤ 31 → c * exp (G * (t - t₀) - (m - 1.7e-8) * (t - t₀) ^ 2) ≤ K * rho s (t - u)) :
      avg (grid bits) (fun t => if |t| ≤ 31 then .ofReal (f t) else 0) ≤ .ofReal (K * (s * (1 + 1 / 2 ^ 27) / (2 * (1 - 1 / 2 ^ 27)))) := by
    refine le_of_eq_of_le (congrArg _ (funext fun t => ?_)) (above (f := fun t => if |t| ≤ 31 then f t else 0) (u := u) hK hs fun t => ?_)
    · split_ifs <;> simp
    · split_ifs with ht
      · exact (two t (ht.trans (by norm_num))).2.trans (hf t ht)
      · rw [mul_zero]; exact mul_nonneg hK (rho_pos ..).le
  have far (z : ℤ) (near : |z - a - t₀| ≤ 1) (rise : 0 ≤ G * (z - a - t₀)) (gap : ∀ t, |t| ≤ 31 → G * (t - t₀) ≤ 0 ∧ 36 ≤ (t - t₀) ^ 2) :
      avg (grid bits) (fun t => if |t| ≤ 31 then .ofReal (f t) else 0) ≤ .ofReal (1 + 5e-7) * onCoset a f := by
    have inside : |z - a| ≤ 52 := abs_le.2 ⟨by linarith [(abs_le.1 near).1, (abs_le.1 h₀).1], by linarith [(abs_le.1 near).2, (abs_le.1 h₀).2]⟩
    have sq : (z - a - t₀) ^ 2 ≤ 1 := sq_abs (z - a - t₀) ▸ pow_le_one₀ (abs_nonneg _) near
    refine (up (K := c * exp (-2.246)) (s := dev (1 / 16)) (u := t₀) (by positivity) (one_le_dev (by norm_num) (by norm_num))
      fun t ht => ?_).trans (le_trans ?_ (mul_le_mul_right (single (c := c * exp (-0.2551)) z inside (by positivity)
        (le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) c0) (two _ inside).1)) _))
    · rw [rho_dev (by norm_num), mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [(gap t ht).1, (gap t ht).2])) c0
    · rw [← ENNReal.ofReal_mul (by norm_num), mul_assoc, mul_div_assoc c, mul_left_comm (1 + 5e-7)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ c0)
      have d : dev (1 / 16) ≤ 2.829 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have p : √(2 * π) ≤ 2.507 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d4]⟩
      have p0 : 0 < √(2 * π) := by positivity
      have e : exp (-2.246) ≤ 0.14 * exp (-0.2551) := by
        have : (7.15 : ℝ) ≤ exp 1.9909 := by
          have := sum_le_exp_of_nonneg (x := 1.9909) (by norm_num) 7
          exact le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) this
        rw [show (-2.246 : ℝ) = -1.9909 + -0.2551 by norm_num, exp_add, exp_neg 1.9909]
        exact mul_le_mul_of_nonneg_right ((inv_anti₀ (by norm_num) this).trans (by norm_num)) (exp_pos _).le
      have x := exp_pos (-0.2551)
      refine (mul_le_mul e (b := 0.14 * exp (-0.2551)) (d := 1.415) ?_ (by unfold dev; positivity) (by positivity)).trans ?_
      · rw [div_le_iff₀ (by norm_num)]; nlinarith
      · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; nlinarith
    · nlinarith
  rcases cases with zero | small | ⟨e, g⟩ | ⟨e, g⟩
  · refine (up (K := 0) (s := 1) (u := 0) le_rfl le_rfl fun t _ => by rw [zero, zero_mul, zero_mul]).trans ?_
    simp
  · have D : (2 : ℝ) ^ 40 ≤ 2 ^ bits := pow_le_pow_right₀ one_le_two hb
    have g : |G| ≤ 0.26 / 2 ^ 40 := by
      push_cast at small
      exact small.trans (div_le_div₀ (by norm_num) (by rw [abs_of_pos (by norm_num)]; linarith) (by norm_num) D)
    have hm : 0 < m - 1.7e-8 := by linarith
    refine (up (K := c * exp (G ^ 2 / (4 * (m - 1.7e-8)))) (s := dev (m - 1.7e-8)) (u := t₀ + G / (2 * (m - 1.7e-8))) (by positivity)
      (one_le_dev hm (by linarith)) fun t _ => le_of_eq ?_).trans (le_trans ?_ (mul_le_mul_right
        (below (c := c * (1 - 1e-11)) (s := dev (m + 1.7e-8)) (by positivity) (one_le_dev (by linarith) (by linarith))
          (sqrt_le_iff.2 ⟨zero_le_two, (div_le_iff₀ (by positivity)).2 (by linarith)⟩) h₀ fun t ht => ?_) _))
    · rw [rho_dev hm, mul_assoc, ← exp_add]; congr 2; field_simp; ring
    · rw [← ENNReal.ofReal_mul (by norm_num), mul_assoc, mul_assoc c, mul_left_comm (1 + 5e-7)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ c0)
      have y : G ^ 2 / (4 * (m - 1.7e-8)) ≤ 1e-9 := by
        have := sq_abs G ▸ pow_le_pow_left₀ (abs_nonneg _) g 2
        rw [div_le_iff₀ (by linarith)]; linarith
      have y0 : 0 ≤ G ^ 2 / (4 * (m - 1.7e-8)) := div_nonneg (sq_nonneg _) (by linarith)
      have e : exp (G ^ 2 / (4 * (m - 1.7e-8))) ≤ 1 + 2e-9 := by
        have := (abs_le.1 (abs_exp_sub_one_le (x := G ^ 2 / (4 * (m - 1.7e-8))) (by rw [abs_of_nonneg y0]; linarith))).2
        rw [abs_of_nonneg y0] at this; linarith
      have s : dev (m - 1.7e-8) ≤ (1 + 1.5e-7) * dev (m + 1.7e-8) := by
        refine sqrt_le_iff.2 ⟨by unfold dev; positivity, ?_⟩
        rw [mul_pow, dev, sq_sqrt (by positivity), mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      have d0 : 0 ≤ dev (m + 1.7e-8) := sqrt_nonneg _
      have := mul_le_mul e s (sqrt_nonneg _) (by norm_num)
      rw [← mul_div_assoc, ← mul_assoc, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    · have inside : |t| ≤ 52 := abs_le.2 ⟨by linarith [(abs_le.1 ht).1, (abs_le.1 h₀).1], by linarith [(abs_le.1 ht).2, (abs_le.1 h₀).2]⟩
      refine le_trans ?_ (two t inside).1
      rw [rho_dev (by linarith), sub_eq_add_neg (G * _), exp_add, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) c0
      have : |G * (t - t₀)| ≤ 0.26 / 2 ^ 40 * 15 := by rw [abs_mul]; exact mul_le_mul g ht (abs_nonneg _) (by norm_num)
      linarith [add_one_le_exp (G * (t - t₀)), (abs_le.1 this).1]
  · have lo := Int.le_ceil (a + t₀); have hi := Int.ceil_lt_add_one (a + t₀)
    refine far ⌈a + t₀⌉ (abs_le.2 ⟨by linarith, by linarith⟩) (mul_nonneg g (by linarith)) fun t ht => ?_
    have := (abs_le.1 ht).2
    exact ⟨mul_nonpos_of_nonneg_of_nonpos g (by linarith), by nlinarith⟩
  · have lo := Int.floor_le (a + t₀); have hi := Int.lt_floor_add_one (a + t₀)
    refine far ⌊a + t₀⌋ (abs_le.2 ⟨by linarith, by linarith⟩) (mul_nonneg_of_nonpos_of_nonpos g (by linarith)) fun t ht => ?_
    have := (abs_le.1 ht).1
    exact ⟨mul_nonpos_of_nonpos_of_nonneg g (by linarith), by nlinarith⟩

/-! ## All entries -/
/-- One entry after the other, where the left side counts within In and the right side within Out. -/
theorem places {α : Type} {n : ℕ} {In Out : α → Prop} (sub : ∀ t, In t → Out t) {a₀ : α} (h₀ : Out a₀) (μ : PMF α) (F : ℝ≥0∞)
    (ν : Fin n → PMF α) (w : (Fin n → α) → ℝ≥0∞) (one : ∀ y, (∀ k, Out (y k)) → ∀ k,
      avg μ (fun t => if In t then w (update y k t) else 0) ≤ F * avg (ν k) fun t => if Out t then w (update y k t) else 0) :
    avg (each n fun _ => μ) (fun y => if ∀ k, In (y k) then w y else 0) ≤
      F ^ n * avg (each n ν) fun y => if ∀ k, Out (y k) then w y else 0 := by
  induction n with
  | zero =>
    simp only [IsEmpty.forall_iff, if_true, pow_zero, one_mul]
    exact le_rfl
  | succ n ih =>
    have box {t} {y : Fin n → α} (ht : Out t) (hy : ∀ k, Out (y k)) (k) : Out (Fin.cons (α := fun _ => α) t y k) := k.cases ht hy
    rw [avg_each, avg_each]
    refine (avg_mono (F' := fun t => F ^ n * avg (each n fun i => ν i.succ) fun y =>
      if ∀ k, Out (y k) then if In t then w (Fin.cons t y) else 0 else 0) _ fun t => ?_).trans ?_
    · by_cases ht : In t
      · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ht, true_and, if_true]
        exact ih _ _ fun y hy k => by simpa only [Fin.cons_update] using one _ (box (sub t ht) hy) k.succ
      · simp only [Fin.forall_fin_succ, Fin.cons_zero, ht, false_and, if_false]
        exact (avg_const ..).trans_le zero_le
    · rw [avg_scale, avg_comm, pow_succ, mul_assoc, avg_comm (ν 0), ← avg_scale _ F]
      refine mul_le_mul_right (avg_mono _ fun y => ?_) _
      by_cases hy : ∀ k, Out (y k)
      · have := one _ (box h₀ hy) 0
        simp only [Fin.update_cons_zero] at this
        simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, hy, implies_true, and_true]
        exact this
      · simp only [if_neg hy]; exact (avg_const ..).trans_le zero_le
theorem ratio {w} (h : Curved 0.13 1.7e-8 w) (hb : 40 ≤ bits) (a : Fin 128 → ℝ) :
    avg (gridGaussian bits) (fun y => if ∀ k, |y k| ≤ 31 then w y else 0) ≤ .ofReal (2 ^ (0.0001 : ℝ)) *
      avg (each 128 fun k => gauss 2 (a k)) fun γ => if ∀ k, |γ k - a k| ≤ 52 then w fun k => γ k - a k else 0 := by
  obtain ⟨f, hf⟩ := h
  rw [normal_eq, avg_each_map (fun k => gauss 2 (a k)) (fun k z => (z : ℝ) - a k) fun y => if ∀ k, |y k| ≤ 52 then w y else 0]
  refine (places (In := fun t : ℝ => |t| ≤ 31) (Out := fun t : ℝ => |t| ≤ 52) (fun _ ht => ht.trans (by norm_num)) (a₀ := 0)
    (by norm_num) (grid bits) (.ofReal (1 + 5e-7)) _ w fun y hy k => ?_).trans (mul_le_mul_left ?_ _)
  · refine (avg_mono _ fun t => ?_).trans ((line ((hf y hy).2 k) hb (a k)).trans (mul_le_mul_right ?_ _))
    · split_ifs with ht
      exacts [(hf _ (Box.update hy k (ht.trans (by norm_num)))).1.le, le_rfl]
    · rw [avg_map]
      refine avg_mono _ fun z => ?_
      split_ifs with ht
      exacts [(hf _ (Box.update hy k ht)).1.ge, le_rfl]
  · rw [← ENNReal.ofReal_pow (by norm_num), Real.rpow_def_of_pos two_pos]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by norm_num)
      ((add_comm ..).trans_le (Real.add_one_le_exp 5e-7)) 128).trans ?_)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have := Real.log_two_gt_d9
    push_cast; linarith
/-- A vector on the grid has an entry beyond 31 with a chance under 2 ^ (-158). -/
theorem tail : avg (gridGaussian bits) (fun y => if ∀ k, |y k| ≤ 31 then 0 else 1) ≤ .ofReal (2 ^ (-158 : ℝ)) := by
  have one : avg (grid bits) (fun t => if |t| ≤ 31 then 0 else 1) ≤ .ofReal (1 / 2 ^ 166) := by
    refine le_of_eq_of_le (congrArg _ (funext fun t => ?_)) ((above (f := fun t => if |t| ≤ 31 then 0 else 1) (K := 1 / 2 ^ 170) (s := 16)
      (u := 0) (by positivity) (by norm_num) fun t => ?_).trans (ENNReal.ofReal_le_ofReal (by norm_num)))
    · split_ifs <;> simp
    split_ifs with ht
    · rw [mul_zero]; exact mul_nonneg (by positivity) (rho_pos ..).le
    have e : exp (-118) ≤ 1 / 2 ^ 170 := by
      rw [exp_neg, one_div]
      refine inv_anti₀ (by positivity) ?_
      rw [← exp_log (x := 2 ^ 170) (by positivity), log_pow, exp_le_exp]
      have := log_two_lt_d9; push_cast; linarith
    have q : 31 ^ 2 ≤ t ^ 2 := (pow_le_pow_left₀ (by norm_num) (not_le.1 ht).le 2).trans_eq (sq_abs _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e (rho_pos ..).le)
    rw [mul_one, rho, rho, ← exp_add, exp_le_exp, sub_zero]; linarith
  have all (n : ℕ) : avg (each n fun _ => grid bits) (fun y => if ∀ k, |y k| ≤ 31 then 0 else 1) ≤ n * .ofReal (1 / 2 ^ 166) := by
    induction n with
    | zero => simp only [IsEmpty.forall_iff, if_true]; exact (avg_const ..).trans_le zero_le
    | succ n ih =>
      rw [avg_each, Nat.cast_succ, add_mul, one_mul, ← avg_const (grid bits) (_ * _)]
      refine le_trans (avg_mono _ fun t => ?_) ((Proof.Hops.Core.avg_add ..).trans_le (add_le_add le_rfl one))
      by_cases ht : |t| ≤ 31
      · simpa only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ht, true_and, if_true, add_zero] using ih
      · simp only [Fin.forall_fin_succ, Fin.cons_zero, ht, false_and, if_false]
        exact (avg_const ..).trans_le le_add_self
  rw [normal_eq]
  refine (all 128).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Real.rpow_neg zero_le_two, show (158 : ℝ) = (158 : ℕ) by norm_num,
    Real.rpow_natCast]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end Graupel.Adaptive.Keygen.Back.Round
