import Ml87.Glaze.Centred.Game.Proof.Figures.Sphere
-- A copy of `Glaze.Centred.Game.Proof.Figures.SphereTails` at the constants of ML-DSA-87.
/-! # One coordinate of a uniform direction: exponential moments and tails -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest
open Finset hiding image
open scoped ENNReal RealInnerProductSpace Nat

/-- An even weight whose even moments are at most those of a normal distribution has at most its exponential moments. -/
theorem integral_exp_le {w : ℝ → ℝ} (hw : Continuous w) (even : ∀ t, w (-t) = w t) {h A s : ℝ} (h0 : 0 ≤ h)
    (pos : ∀ t ∈ Set.Ioc 0 h, 0 ≤ w t) (hm : ∀ k : ℕ, 2 * (∫ t in (0 : ℝ)..h, w t * t ^ (2 * k)) / (2 * k)! ≤ A * (s ^ k / k !)) (b : ℝ) :
    ∫ t in (-h)..h, w t * exp (b * t) ≤ A * exp (s * b ^ 2) := by
  let F (k : ℕ) (t : ℝ) : ℝ := b ^ (2 * k) * (2 * (w t * t ^ (2 * k)) / (2 * k)!)
  have one (k : ℕ) : ∫ t in Set.Ioc 0 h, F k t ≤ A * ((s * b ^ 2) ^ k / k !) := by
    rw [integral_const_mul, integral_div, integral_const_mul, ← intervalIntegral.integral_of_le h0, mul_pow, pow_mul]
    refine (mul_le_mul_of_nonneg_left (hm k) (by positivity)).trans_eq (by ring)
  have F0 (k : ℕ) : ∀ t ∈ Set.Ioc 0 h, 0 ≤ F k t := fun t ht => by
    have := pos t ht
    simp only [F, pow_mul]; positivity
  have E : HasSum (fun k : ℕ => A * ((s * b ^ 2) ^ k / k !)) (A * exp (s * b ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp (s * b ^ 2)).mul_left A
  have S := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Set.Ioc 0 h)) (F := F)
    (fun k => Continuous.integrableOn_Ioc (by fun_prop))
    (E.summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) fun k =>
      (setIntegral_congr_fun measurableSet_Ioc fun t ht => Real.norm_of_nonneg (F0 k t ht)).trans_le (one k))
  refine le_trans (le_of_eq ?_) (hasSum_le one S E)
  have neg := intervalIntegral.integral_comp_neg (a := 0) (b := h) fun t : ℝ => w t * exp (b * t)
  rw [neg_zero] at neg
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), ← neg,
    ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_of_le h0]
  congr 1; funext t
  have := ((Real.hasSum_cosh (b * t)).mul_left (2 * w t)).tsum_eq
  rw [cosh_eq] at this
  rw [even, mul_neg, show ∑' k, F k t = _ from (tsum_congr fun k => by simp only [F]; ring).trans this]
  ring

/-- The uniform distribution on `[-h, h]` has at most the exponential moments of a normal one with variance `h²/3`. -/
theorem integral_exp_flat {h : ℝ} (h0 : 0 ≤ h) (b : ℝ) : ∫ t in (-h)..h, exp (b * t) ≤ 2 * h * exp (h ^ 2 / 6 * b ^ 2) := by
  have key (k : ℕ) : 6 ^ k * k ! ≤ (2 * k + 1)! := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ (2 * k + 1 + 1),
        Nat.factorial_succ (2 * k + 1), pow_succ]
      calc 6 ^ k * 6 * ((k + 1) * k !) = 3 * ((2 * k + 1 + 1) * (6 ^ k * k !)) := by ring
        _ ≤ _ := by gcongr; omega
  refine le_trans (by simp) (integral_exp_le (w := fun _ => 1) (A := 2 * h) (s := h ^ 2 / 6) continuous_const (fun _ => rfl) h0
    (fun _ _ => zero_le_one) (fun k => ?_) b)
  have : (6 : ℝ) ^ k * k ! ≤ (2 * k + 1) * (2 * k)! := by exact_mod_cast (key k).trans_eq (Nat.factorial_succ _)
  simp only [one_mul, integral_pow]
  rw [zero_pow (by omega), div_pow, ← pow_mul]
  push_cast
  calc _ = 2 * h * h ^ (2 * k) / ((2 * k + 1) * (2 * k)!) := by field_simp; ring
    _ ≤ 2 * h * h ^ (2 * k) / (6 ^ k * k !) := by gcongr
    _ = _ := by field_simp

theorem halfMoment_even_le (k : ℕ) : 2 * (halfMoment (2 * k) : ℝ) / (2 * k)! ≤ 1 * ((1 / 514) ^ k / k !) := by
  induction k with
  | zero => simp [halfMoment]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ (2 * k), Nat.factorial_succ k, halfMoment, pow_succ]
    push_cast
    calc _ = 2 * (halfMoment (2 * k) : ℝ) / (2 * k)! * (1 / ((2 * k + 257) * (2 * k + 2))) := by field_simp; ring
      _ ≤ 1 * ((1 / 514) ^ k / k !) * (1 / (257 * (2 * k + 2))) := by gcongr; linarith [(by positivity : (0 : ℝ) ≤ 2 * k)]
      _ = _ := by field_simp; ring

theorem projLaw_mgf (b : ℝ) : ∫ t, exp (b * t) ∂projLaw 256 1 ≤ exp (b ^ 2 / 514) := by
  have := setIntegral_projLaw (fun t => exp (b * t)) MeasurableSet.univ
  rw [Measure.restrict_univ, Set.univ_inter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)] at this
  rw [this]
  refine (integral_exp_le (w := fun t => dens * (1 - t ^ 2) ^ 127) (A := 1) (s := 1 / 514) (by fun_prop) (fun t => by simp only [neg_sq])
    zero_le_one (fun t ht => mul_nonneg dens_pos.le (pow_nonneg (by nlinarith [ht.1, ht.2]) _)) (fun k => ?_) b).trans_eq (by ring_nf)
  refine le_trans (le_of_eq ?_) (halfMoment_even_le k)
  rw [halfMoment_eq, betaInt, ← intervalIntegral.integral_const_mul dens]
  congr 3; funext t; ring

/-- The inner product with a fixed vector is one coordinate, scaled. -/
theorem map_inner (v : Vec 257) : (sphereLaw 257).map (fun u => ⟪v, u⟫) = (projLaw 256 1).map (‖v‖ * ·) := by
  have := sphereLaw_map_inner 256 (-v) ‖v‖ (norm_neg v) (norm_nonneg v)
  simp only [inner_neg_left, neg_neg] at this
  rw [this, projLaw, projLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext u; simp

theorem sphereMgf : SphereMgf := fun v => by
  rw [← integral_map (f := exp) (by fun_prop : AEMeasurable (fun u : Vec 257 => ⟪v, u⟫) _) (by fun_prop), map_inner,
    integral_map (by fun_prop) (by fun_prop)]
  exact projLaw_mgf _

/-- The chance of a cap. -/
theorem projLaw_Ici_le {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1) : projLaw 256 1 (Set.Ici a) ≤ .ofReal (dens * (1 - a ^ 2) ^ 128 / (256 * a)) := by
  have := projLaw_prob 256 1
  have e := setIntegral_projLaw (fun _ => 1) (measurableSet_Ici (a := a))
  rw [setIntegral_const, smul_eq_mul, mul_one,
    show Set.Ici a ∩ Set.Icc (-1) 1 = Set.Icc a 1 from Set.ext fun t => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith [h.1], h.2⟩⟩,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1] at e
  rw [← ofReal_measureReal, e]
  refine ENNReal.ofReal_le_ofReal ((intervalIntegral.integral_mono_on (g := fun t => dens / a * (t * (1 - t ^ 2) ^ 127)) h1
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_).trans_eq ?_)
  · have p : 0 ≤ dens * (1 - t ^ 2) ^ 127 := mul_nonneg dens_pos.le (pow_nonneg (by nlinarith [ht.1, ht.2]) _)
    calc _ ≤ dens * (1 - t ^ 2) ^ 127 * (t / a) := mul_le_mul_of_nonneg_left ((one_le_div h0).2 ht.1) p
      _ = _ := by ring
  · rw [intervalIntegral.integral_const_mul, integral_cap]
    generalize 1 - a ^ 2 = x
    push_cast; field_simp; ring

theorem dens_le : dens ≤ 6.38 := by
  have : 100 * 255‼ ≤ 638 * (2 ^ 128 * 127 !) := by decide +kernel
  have : (100 : ℝ) * (255‼ : ℕ) ≤ 638 * (2 ^ 128 * (127 ! : ℕ)) := by exact_mod_cast this
  rw [dens, div_le_iff₀ (by positivity)]
  generalize (2 : ℝ) ^ 128 * (127 ! : ℕ) = y, ((255‼ : ℕ) : ℝ) = x at *
  linarith

set_option exponentiation.threshold 1000 in
theorem longRare : LongRare := by
  let a : ℝ := 6561 / 8192
  let v (p : Fin 257 × Bool) : Vec 257 := EuclideanSpace.single p.1 (if p.2 then 1 else -1)
  have one (p : Fin 257 × Bool) : sphereLaw 257 {u | a ≤ ⟪v p, u⟫} ≤ .ofReal (6.38 * (1 - a ^ 2) ^ 128 / (256 * a)) := by
    have n : ‖v p‖ = 1 := by simp only [v, PiLp.norm_single]; split_ifs <;> simp
    have := map_inner (v p)
    simp only [n, one_mul, Measure.map_id'] at this
    refine le_trans (le_of_eq ?_) ((projLaw_Ici_le (a := a) (by norm_num [a]) (by norm_num [a])).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [← this, Measure.map_apply (by fun_prop) measurableSet_Ici]; rfl
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right dens_le (by positivity)) (by positivity)
  refine (measure_mono (t := ⋃ p, {u | a ≤ ⟪v p, u⟫}) fun u hu => ?_).trans ((measure_iUnion_fintype_le _ _).trans
    ((sum_le_sum fun p _ => one p).trans ?_))
  · obtain ⟨t, ht⟩ := hu
    obtain ⟨e, e'⟩ := abs_le.1 (abs_sub_round (2 ^ 12 * u t))
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, v, a, EuclideanSpace.inner_single_left]
    generalize round (2 ^ 12 * u t) = z at *
    rcases lt_abs.1 ht with h | h
    · have : (3281 : ℝ) ≤ z := by exact_mod_cast h
      exact ⟨(t, true), by simp; linarith⟩
    · have : (3281 : ℝ) ≤ -z := by exact_mod_cast h
      exact ⟨(t, false), by simp; linarith⟩
  · rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
      ENNReal.ofReal_rpow_of_pos two_pos]
    refine ENNReal.ofReal_le_ofReal (le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_)
    rw [← rpow_natCast (2 ^ _), ← rpow_mul zero_le_two, show (-185.2 : ℝ) * (5 : ℕ) = -(926 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, a]
    norm_num

end Glaze.Game.Qty
