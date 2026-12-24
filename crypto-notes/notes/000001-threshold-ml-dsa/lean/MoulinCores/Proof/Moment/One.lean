import MoulinCores.Proof.Moment.Covers
import MoulinCores.Proof.Moment.Product

/-! # The moment at one place -/
noncomputable section
namespace MoulinCores.Moment
open Common Common.Gauss Finset Real
open scoped ENNReal
set_option exponentiation.threshold 300

theorem excess_series (x : ℝ) : HasSum (fun n : ℕ => x ^ (n + 2) / (n + 2).factorial) (excess x) := by
  have := (hasSum_nat_add_iff' 2).2 (NormedSpace.expSeries_div_hasSum_exp x)
  rw [← exp_eq_exp_ℝ] at this
  simpa [sum_range_succ, excess, sub_sub] using this
theorem excess_scale {l t : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (t0 : 0 ≤ t) : excess (l * t) ≤ l ^ 2 * excess t :=
  hasSum_le (fun n => by
    rw [mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one l0 l1 (by omega)) (by positivity)) (excess_series _) ((excess_series t).mul_left _)
theorem excess_neg {w : ℝ} (h : 0 ≤ w) : excess (-w) ≤ w ^ 2 / 2 := by
  have q := quadratic_le_exp_of_nonneg h
  have p : 0 < 1 - w + w ^ 2 / 2 := by nlinarith [sq_nonneg (w - 1)]
  have : exp (-w) ≤ 1 - w + w ^ 2 / 2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left q p.le, sq_nonneg (w ^ 2)]
  unfold excess; linarith

/-- One term of the moment. -/
theorem term_le {P T α n up dn : ℝ} (hP : 0 < P) (hα : 0 ≤ α) (hn : 0 ≤ n) (ha : α * n ≤ 9.81) (u0 : 0 ≤ up) (d0 : 0 ≤ dn)
    (lo : exp (-(n * (dn + 1 / 2 ^ 100))) * P ≤ T) (hi : T ≤ exp (n * (up + 1 / 2 ^ 100)) * P) :
    T ^ α / P ^ (α - 1) ≤ P + α * (T - P) + P * ((α * n) ^ 2 * price up dn) := by
  have hT : 0 < T := lt_of_lt_of_le (by positivity) lo
  obtain ⟨y, rfl⟩ : ∃ y, T = exp y * P := ⟨log (T / P), by rw [exp_log (by positivity), div_mul_cancel₀ _ hP.ne']⟩
  have lo := exp_le_exp.1 (le_of_mul_le_mul_right lo hP)
  have hi := exp_le_exp.1 (le_of_mul_le_mul_right hi hP)
  have e : (exp y * P) ^ α / P ^ (α - 1) = P * exp (α * y) := by
    rw [mul_rpow (exp_pos _).le hP.le, ← exp_mul, rpow_sub_one hP.ne', mul_comm y]
    have := rpow_pos_of_pos hP α
    field_simp
  have an : 0 ≤ α * n := by positivity
  have x : excess (α * y) ≤ (α * n) ^ 2 * price up dn := by
    rcases le_total 0 y with h | h
    · calc _ ≤ excess (α * n / 9.81 * (9.81 * (up + 1 / 2 ^ 100))) := excess_mono (by positivity) (by
            calc _ ≤ α * (n * (up + 1 / 2 ^ 100)) := by gcongr
              _ = _ := by field_simp)
        _ ≤ (α * n / 9.81) ^ 2 * excess (9.81 * (up + 1 / 2 ^ 100)) :=
            excess_scale (by positivity) (by rwa [div_le_one (by norm_num)]) (by positivity)
        _ = (α * n) ^ 2 * (excess (9.81 * (up + 1 / 2 ^ 100)) / 9.81 ^ 2) := by ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · have w : 0 ≤ α * -y := mul_nonneg hα (by linarith)
      calc _ = excess (-(α * -y)) := by ring_nf
        _ ≤ (α * -y) ^ 2 / 2 := excess_neg w
        _ ≤ (α * (n * (dn + 1 / 2 ^ 100))) ^ 2 / 2 := by gcongr; linarith
        _ = (α * n) ^ 2 * ((dn + 1 / 2 ^ 100) ^ 2 / 2) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
  rw [e]
  have := mul_le_mul_of_nonneg_left (add_one_le_exp y) hα
  unfold excess at x
  nlinarith [mul_le_mul_of_nonneg_left x hP.le, mul_le_mul_of_nonneg_left this hP.le]

theorem mean_entry_Icc (f : ℤ → ℝ) (h : ∀ x, 0 ≤ f x) :
    mean entry (fun x => .ofReal (f x)) = .ofReal (∑ x ∈ Icc (-28 : ℤ) 28, mass x * f x) := by
  rw [mean, tsum_eq_sum (s := Icc (-28 : ℤ) 28) fun x hx => by
      rw [entry_apply, mass_of_lt (by rw [mem_Icc, ← abs_le] at hx; omega)]; simp,
    ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (mass_nonneg x) (h x)]
  exact sum_congr rfl fun x _ => by rw [entry_apply, ENNReal.ofReal_mul (mass_nonneg x)]

section
variable (k : ℕ) (n : ℤ) (o : ℝ)
/-- The tilted mass, as a real number. -/
def tilt (z : ℤ) : ℝ := ∑ x ∈ Icc (-28 : ℤ) 28, mass x * (exp (ratioAt k n x) *
  (rho √(smoothing k) ((z - n : ℤ) - (stepSize k * x + o)) / theta √(smoothing k) (stepSize k * x + o)))
variable {k} (hk : Scale k)
include hk
theorem step_pos : 0 < stepSize k := by linarith [le_stepSize hk]
theorem step_le : stepSize k ≤ 30700 := by rcases hk with rfl | rfl | rfl <;> norm_num [stepSize]
theorem width_eq : √(smoothing k) = √1.7 * stepSize k := by
  rw [smoothing, sqrt_mul (by norm_num), sqrt_sq (step_pos hk).le]
theorem width_ge : 3 ≤ √(smoothing k) := le_sqrt_of_sq_le (by have := le_stepSize hk; unfold smoothing; nlinarith)
theorem tiltedAt_eq (z : ℤ) : tiltedAt k n o z = .ofReal (tilt k n o z) := by
  have w : √(smoothing k) ≠ 0 := by linarith [width_ge hk]
  rw [tilt, ← mean_entry_Icc _ fun x => mul_nonneg (exp_pos _).le (div_nonneg (rho_pos _ _).le (theta_pos' w _).le), tiltedAt]
  simp only [gauss_apply w, ENNReal.ofReal_mul (exp_pos _).le]
theorem plainAt_eq (z : ℤ) : plainAt k o z = .ofReal (tilt k 0 o z) := by
  rw [← tiltedAt_eq 0 o hk]; simp [plainAt, tiltedAt, ratioAt]
theorem hasSum_tilt : HasSum (tilt k n o) (totalAt k n) := by
  have w : 0 < √(smoothing k) := by linarith [width_ge hk]
  rw [totalAt, mean_entry_Icc _ fun x => (exp_pos _).le, ENNReal.toReal_ofReal (sum_nonneg fun x _ => mul_nonneg (mass_nonneg x) (exp_pos _).le)]
  refine hasSum_sum fun x _ => HasSum.mul_left _ ?_
  have := ((Equiv.subRight n).hasSum_iff.2 (summable_rho w (stepSize k * x + o)).hasSum).div_const (theta √(smoothing k) (stepSize k * x + o))
  rw [← theta, div_self (theta_pos w _).ne'] at this
  simpa using this.mul_left (exp (ratioAt k n x))
theorem tilt_mem (z : ℤ) : let m := 90 / 107 * ((z - o) / stepSize k)
    let B := exp (-(107 / 1620 * m ^ 2)) * ripple (m - n / stepSize k); let θ := √(smoothing k) * √(2 * π)
    B / (θ * (1 + delta 3)) ≤ tilt k n o z ∧ tilt k n o z ≤ B / (θ * (1 - delta 3)) := by
  intro m B θ
  have s := step_pos hk
  have w := width_ge hk
  have d := delta_lt_one (a := 3) (by norm_num)
  have d0 := delta_nonneg 3
  have θ0 : 0 < θ := mul_pos (by linarith) (by positivity)
  have e (x : ℤ) : mass x * (exp (ratioAt k n x) * (rho √(smoothing k) ((z - n : ℤ) - (stepSize k * x + o)) /
      theta √(smoothing k) (stepSize k * x + o))) =
      exp (-(107 / 1620 * m ^ 2)) * (wt x * bell (x - (m - n / stepSize k))) / theta √(smoothing k) (stepSize k * x + o) := by
    rw [← mul_div_assoc, ← mul_div_assoc, wt, bell, rho, mul_assoc (mass x), mul_left_comm (exp _) (mass x), ← exp_add, ← exp_add, ← exp_add]
    congr 3
    rw [sq_sqrt (by unfold smoothing; positivity), smoothing, ratioAt]
    simp only [m]; push_cast; field_simp; ring
  simp only [tilt, e, B, ripple, mul_sum, sum_div]
  constructor <;> refine sum_le_sum fun x _ => ?_ <;> have t := theta_mem (by norm_num) w (stepSize k * x + o) <;>
    have := mul_nonneg (exp_pos (-(107 / 1620 * m ^ 2))).le (mul_nonneg (wt_nonneg x) (bell_pos (x - (m - n / stepSize k))).le)
  · exact div_le_div_of_nonneg_left this (theta_pos (by linarith) _) t.2
  · exact div_le_div_of_nonneg_left this (mul_pos θ0 (by linarith)) t.1
end

theorem delta_small : delta 3 ≤ 1 / 2 ^ 255 := delta_three_le.trans (by
  rw [show (1 : ℝ) / 2 ^ 255 = 2 ^ (-(255 : ℝ)) by rw [rpow_neg (by norm_num), one_div]; norm_num]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

/-- The normalising sums move the ratio by less than the slack of the price. -/
theorem absorb {P T S S' C θ n up dn : ℝ} (hθ : 0 < θ) (hC : 0 < C) (hS : 0 < S) (hn : 1 / 30700 ≤ n)
    (p : C * S / (θ * (1 + delta 3)) ≤ P ∧ P ≤ C * S / (θ * (1 - delta 3)))
    (t : C * S' / (θ * (1 + delta 3)) ≤ T ∧ T ≤ C * S' / (θ * (1 - delta 3))) (s : exp (-(n * dn)) * S ≤ S' ∧ S' ≤ exp (n * up) * S) :
    exp (-(n * (dn + 1 / 2 ^ 100))) * P ≤ T ∧ T ≤ exp (n * (up + 1 / 2 ^ 100)) * P := by
  have d := delta_small
  have d0 := delta_nonneg 3
  have d1 : delta 3 ≤ 1 / 3 := d.trans (by norm_num)
  have r : 1 + delta 3 ≤ exp (n * (1 / 2 ^ 100)) * (1 - delta 3) := by
    have : 3 * delta 3 ≤ n * (1 / 2 ^ 100) := by
      calc _ ≤ 3 * (1 / 2 ^ 255 : ℝ) := by gcongr
        _ ≤ 1 / 30700 * (1 / 2 ^ 100) := by norm_num
        _ ≤ _ := by gcongr
    nlinarith [add_one_le_exp (n * (1 / 2 ^ 100))]
  have swap {X : ℝ} (hX : 0 ≤ X) : X / (θ * (1 - delta 3)) ≤ exp (n * (1 / 2 ^ 100)) * (X / (θ * (1 + delta 3))) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hθ (by linarith)) (by positivity)]
    calc _ = X * θ * (1 + delta 3) := by ring
      _ ≤ X * θ * (exp (n * (1 / 2 ^ 100)) * (1 - delta 3)) := by gcongr
      _ = _ := by ring
  have S0 : 0 < S' := lt_of_lt_of_le (by positivity) s.1
  constructor
  · calc _ ≤ exp (-(n * (dn + 1 / 2 ^ 100))) * (exp (n * (1 / 2 ^ 100)) * (C * S / (θ * (1 + delta 3)))) := by
          gcongr; exact p.2.trans (swap (by positivity))
      _ = C * (exp (-(n * dn)) * S) / (θ * (1 + delta 3)) := by
          rw [← mul_assoc, ← exp_add, show -(n * (dn + 1 / 2 ^ 100)) + n * (1 / 2 ^ 100) = -(n * dn) by ring]; ring
      _ ≤ _ := le_trans (by gcongr; exact s.1) t.1
  · calc _ ≤ exp (n * (1 / 2 ^ 100)) * (C * (exp (n * up) * S) / (θ * (1 + delta 3))) :=
          t.2.trans ((swap (by positivity)).trans (by gcongr; exact s.2))
      _ = exp (n * (up + 1 / 2 ^ 100)) * (C * S / (θ * (1 + delta 3))) := by rw [mul_add n, exp_add]; ring
      _ ≤ _ := by gcongr; exact p.1

theorem onePlace : OnePlace := by
  intro k n o α hk hn h2 h1
  have Δ := le_stepSize hk
  have Δ0 := step_pos hk
  have w := width_ge hk
  have d := delta_small
  have d0 := delta_nonneg 3
  have d1 : delta 3 ≤ 1 / 100000 := d.trans (by norm_num)
  have θ0 : 0 < √(smoothing k) * √(2 * π) := mul_pos (by linarith) (by positivity)
  have pos (n z : ℤ) : 0 < tilt k n o z := lt_of_lt_of_le (by have := ripple_pos (90 / 107 * ((z - o) / stepSize k) - n / stepSize k); positivity)
    (tilt_mem n o hk z).1
  have one := hasSum_tilt 0 o hk
  rw [totalAt_zero] at one
  have close (g : ℤ → ℝ) (G : ℝ) (hg : HasSum g G) (le : ∀ z, tilt k n o z ^ α / tilt k 0 o z ^ (α - 1) ≤ g z) :
      ∑' z, tiltedAt k n o z ^ α / plainAt k o z ^ (α - 1) ≤ .ofReal G := by
    rw [← hg.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun z => le_trans (by have := pos n z; have := pos 0 z; positivity) (le z)) hg.summable]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [tiltedAt_eq n o hk, plainAt_eq o hk, ENNReal.ofReal_rpow_of_pos (pos _ _), ENNReal.ofReal_rpow_of_pos (pos _ _),
      ← ENNReal.ofReal_div_of_pos (rpow_pos_of_pos (pos _ _) _)]
    exact ENNReal.ofReal_le_ofReal (le z)
  by_cases n0 : n = 0
  · subst n0
    refine (close _ _ one fun z => ?_).trans (by simp [totalAt_zero])
    have := rpow_pos_of_pos (pos 0 z) α
    rw [rpow_sub_one (pos 0 z).ne']; field_simp; rfl
  obtain ⟨ε, ε1, εn⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ε * n = |(n : ℝ)| ∧ ∀ t, ripple (ε * t) = ripple t := by
    rcases le_total 0 (n : ℝ) with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul], by simp⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h, neg_one_mul], fun t => by rw [neg_one_mul, ripple_neg]⟩
  have a1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs n0
  have a2 : |(n : ℝ)| ≤ 196 := by exact_mod_cast hn
  obtain ⟨f, f0, fc, fs⟩ := cover_all
  have sabs : |ε * (90 / 107 / stepSize k)| = 90 / 107 / stepSize k := by rw [abs_mul, ε1, one_mul, abs_of_pos (by positivity)]
  have fs := fs (ε * (90 / 107 / stepSize k)) (-(ε * (90 / 107 / stepSize k) * o)) (abs_pos.1 (by rw [sabs]; positivity))
    (by rw [sabs, div_le_iff₀ Δ0]; linarith)
  simp only [show ∀ z : ℤ, ε * (90 / 107 / stepSize k) * z + -(ε * (90 / 107 / stepSize k) * o) = ε * (90 / 107 * ((z - o) / stepSize k)) from
    fun z => by ring, sabs] at fs
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top fs
  have sm := ENNReal.summable_toReal fin
  have sv := ENNReal.toReal_le_of_le_ofReal (by positivity) fs
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top] at sv
  simp only [ENNReal.toReal_ofReal (f0 _)] at sm sv
  have θ1 : 0 < √(smoothing k) * √(2 * π) * (1 - delta 3) := mul_pos θ0 (by linarith)
  refine (close _ _ ((one.add (((hasSum_tilt n o hk).sub one).mul_left α)).add
    (sm.hasSum.mul_left ((α * (|(n : ℝ)| / stepSize k)) ^ 2 / (√(smoothing k) * √(2 * π) * (1 - delta 3))))) fun z => ?_).trans
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_))
  · obtain ⟨up, dn, u0, dn0, sl, c⟩ := fc (ε * (90 / 107 * ((z - o) / stepSize k))) (Set.mem_Ici.2 (abs_nonneg _))
    have p := tilt_mem 0 o hk z
    have t := tilt_mem n o hk z
    simp only [Int.cast_zero, zero_div, sub_zero] at p t
    generalize 90 / 107 * ((z - o) / stepSize k) = m at p t sl c ⊢
    have sl := sl (|(n : ℝ)| / stepSize k) (by positivity) (by rw [div_le_iff₀ Δ0]; linarith)
    rw [← εn.1, mul_div_assoc, ← mul_sub, εn.2, εn.2, ← mul_div_assoc, εn.1] at sl
    obtain ⟨lo, hi⟩ := absorb θ0 (exp_pos _) (ripple_pos m) (by rw [le_div_iff₀ Δ0]; linarith [step_le hk]) p t sl
    refine (term_le (pos 0 z) (by linarith) (by positivity) ?_ u0 dn0 lo hi).trans (add_le_add le_rfl ?_)
    · have : |(n : ℝ)| / stepSize k ≤ 196 / 20460 := by gcongr
      nlinarith [div_nonneg (abs_nonneg (n : ℝ)) Δ0.le]
    · rw [εn.2, mul_pow, ← sq_abs ε, ε1, one_pow, one_mul] at c
      have := price_nonneg up dn
      calc _ ≤ exp (-(107 / 1620 * m ^ 2)) * ripple m / (√(smoothing k) * √(2 * π) * (1 - delta 3)) *
            ((α * (|(n : ℝ)| / stepSize k)) ^ 2 * price up dn) := by gcongr; exact p.2
        _ = (α * (|(n : ℝ)| / stepSize k)) ^ 2 / (√(smoothing k) * √(2 * π) * (1 - delta 3)) *
            (exp (-(107 / 1620 * m ^ 2)) * ripple m * price up dn) := by ring
        _ ≤ _ := by gcongr
  · have r : (3.2682 : ℝ) ≤ √1.7 * √(2 * π) := by
      rw [← sqrt_mul (by norm_num)]; exact le_sqrt_of_sq_le (by nlinarith [pi_gt_d6])
    have θ2 : 3.2682 * stepSize k * (1 - 1 / 100000) ≤ √(smoothing k) * √(2 * π) * (1 - delta 3) := by
      rw [width_eq hk, mul_right_comm √1.7]; gcongr
    rw [show (α * (|(n : ℝ)| / stepSize k)) ^ 2 = (α * n / stepSize k) ^ 2 by rw [mul_pow, div_pow, sq_abs]; ring]
    calc _ ≤ (α * n / stepSize k) ^ 2 / (3.2682 * stepSize k * (1 - 1 / 100000)) * (1 / 2 ^ 71 / (90 / 107 / stepSize k)) := by
          gcongr; exact tsum_nonneg fun z => f0 _
      _ = (α * n / stepSize k) ^ 2 * (107 / 90 / (3.2682 * (1 - 1 / 100000)) / 2 ^ 71) := by field_simp
      _ ≤ _ := by gcongr; norm_num

end MoulinCores.Moment
