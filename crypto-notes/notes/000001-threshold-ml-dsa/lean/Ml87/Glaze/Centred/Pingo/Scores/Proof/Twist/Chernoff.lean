import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Plan
import Ml87.Glaze.Pingo.Scores.Proof.Product
-- A copy of `Glaze.Centred.Pingo.Scores.Proof.Twist.Chernoff` at the constants of ML-DSA-87.
/-! # Lemma R: two tails by Chernoff's bound -/
noncomputable section
namespace Pingo.Scores.Twist
open MeasureTheory ProbabilityTheory Real Finset Classical Pingo.Scores.Proof
open scoped ENNReal

theorem card_read_chernoff (t : Fin 257) : #{j : Fin 129 | 2 * j.val < len t} = (len t + 1) / 2 := by
  rw [filter_congr (q := fun j : Fin 129 => j.val < (len t + 1) / 2) fun j _ => by omega, Fin.card_filter_val_lt, min_eq_right]
  unfold len; omega

theorem measurable_big (h : WordLaw) : MeasurableSet big := 
  h.2.1 (MeasurableSet.of_discrete (s := {x : Glaze.Game.Spec.Words | 2 ^ 28 ≤ x.1.val}))

theorem factor_prob (h : WordLaw) (t : Fin 257) (j : Fin 129) :
    IsProbabilityMeasure (if 2 * j.val < len t then unit else unit[|big]) := by
  haveI := h.1
  split_ifs
  · infer_instance
  · refine cond_isProbabilityMeasure fun z => ?_
    have := prob_add_prob_compl (μ := unit) (measurable_big h)
    rw [z, zero_add, h.2.2.2.1] at this
    exact absurd this (pow_lt_one₀ zero_le (by norm_num) (by norm_num)).ne

theorem chernoff (h : WordLaw) {f : Fin 257 → ℝ × ℝ → ℝ} (mf : ∀ t, Measurable (f t)) {b : Fin 257 → ℝ}
    (hb : ∀ t, ∫⁻ u, .ofReal (exp (f t u)) ∂unit ≤ .ofReal (exp (b t))) (S : ℝ) :
    Measure.pi base {ω | S ≤ ∑ t, ∑ j with 2 * j.val < len t, f t (ω t j)} ≤
      .ofReal (exp (∑ t, ((len t + 1) / 2 : ℕ) * b t - S)) := by
  haveI := fun t => (h.2.2.2.2 t).1
  haveI := factor_prob h
  let g (t : Fin 257) (j : Fin 129) (u : ℝ × ℝ) : ℝ≥0∞ := if 2 * j.val < len t then .ofReal (exp (f t u)) else 1
  have mg : ∀ t j, Measurable (g t j) := fun t j => by
    unfold g; split_ifs
    exacts [(mf t).exp.ennreal_ofReal, measurable_const]
  have mp : ∀ t, Measurable fun w : Reals => ∏ j, g t j (w j) := fun t =>
    Finset.measurable_prod _ fun j _ => (mg t j).comp (measurable_pi_apply j)
  have e : ∀ ω : Fin 257 → Reals, ∏ t, ∏ j, g t j (ω t j) =
      .ofReal (exp (∑ t, ∑ j with 2 * j.val < len t, f t (ω t j))) := fun ω => by
    rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
    refine prod_congr rfl fun t _ => ?_
    rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, prod_filter]
  have tot : ∫⁻ ω, ∏ t, ∏ j, g t j (ω t j) ∂Measure.pi base ≤ .ofReal (exp (∑ t, ((len t + 1) / 2 : ℕ) * b t)) := by
    rw [lintegral_pi_prod base mp, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
    refine prod_le_prod' fun t _ => ?_
    rw [base, lintegral_pi_prod _ (mg t), exp_nat_mul, ENNReal.ofReal_pow (exp_pos _).le, ← card_read_chernoff, ← prod_const, prod_filter]
    refine prod_le_prod' fun j _ => ?_
    by_cases c : 2 * j.val < len t
    · simp only [g, if_pos c]; exact hb t
    · haveI := factor_prob h t j
      simp only [g, if_neg c, lintegral_const, one_mul] at *
      exact prob_le_one
  have mk := meas_ge_le_lintegral_div (μ := Measure.pi base) (Finset.measurable_prod univ fun t _ =>
    (mp t).comp (measurable_pi_apply t)).aemeasurable (ε := .ofReal (exp S)) (by simpa using exp_pos S) ENNReal.ofReal_ne_top
  rw [exp_sub, ENNReal.ofReal_div_of_pos (exp_pos S)]
  refine le_trans (measure_mono fun ω hω => ?_) (mk.trans (ENNReal.div_le_div_right tot _))
  show ENNReal.ofReal (exp S) ≤ ∏ t, ∏ j, g t j (ω t j)
  rw [e]; exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 hω)

theorem exp_le_half_pow {x : ℝ} (n : ℕ) (h : x ≤ -(n * 0.6931471808)) : ENNReal.ofReal (exp x) ≤ 2⁻¹ ^ n := by
  have : exp x ≤ 2⁻¹ ^ n := by
    rw [← exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), ← exp_nat_mul, log_inv]
    exact exp_le_exp.2 (by nlinarith [log_two_lt_d9, Nat.cast_nonneg (α := ℝ) n])
  refine (ENNReal.ofReal_le_ofReal this).trans_eq ?_
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem measurable_ray_chernoff : Measurable ray := by unfold ray; fun_prop

/-- A mean over the unit square of a function that the first real bounds. -/
theorem lintegral_unit_le {F : ℝ × ℝ → ℝ≥0∞} {G : ℝ → ℝ} (hG : IntervalIntegrable G volume 0 1) (mG : Measurable G)
    (h0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ G x) (h : ∀ u : ℝ × ℝ, u.1 ∈ Set.Ioo (0 : ℝ) 1 → F u ≤ .ofReal (G u.1)) :
    ∫⁻ u, F u ∂unit ≤ .ofReal (∫ x in (0 : ℝ)..1, G x) := by
  haveI : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
  have r : volume.restrict (Set.Ico (0 : ℝ) 1) = volume.restrict (Set.Ioo 0 1) := Measure.restrict_congr_set Ioo_ae_eq_Ico.symm
  have a : ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1), x ∈ Set.Ioo (0 : ℝ) 1 := r ▸ ae_restrict_mem measurableSet_Ioo
  unfold unit
  refine (lintegral_mono_ae ((measurePreserving_fst.quasiMeasurePreserving.ae a).mono h)).trans_eq ?_
  rw [measurePreserving_fst.lintegral_comp mG.ennreal_ofReal, r, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal (hG.1.mono_set Set.Ioo_subset_Ioc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo h0)]

theorem ray_sq {u : ℝ × ℝ} (h : u.1 ∈ Set.Ioo (0 : ℝ) 1) : ray u ^ 2 = -2 * log u.1 :=
  sq_sqrt (by nlinarith [log_neg h.1 h.2])

theorem pairs_sum : ∑ t : Fin 257, (len t + 1) / 2 = 16641 := by decide +kernel

theorem largeSum_of (h : WordLaw) : LargeSum := by
  have hb : ∀ _ : Fin 257, ∫⁻ u, .ofReal (exp (0.0574 * ray u ^ 2)) ∂unit ≤ .ofReal (exp 0.122) := fun _ => by
    refine (lintegral_unit_le (G := fun x => x ^ (-0.1148 : ℝ)) (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      (by fun_prop) (fun x hx => (rpow_pos_of_pos hx.1 _).le) fun u hu => le_of_eq ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [ray_sq hu, rpow_def_of_pos hu.1]; congr 2; ring
    · rw [integral_rpow (.inl (by norm_num)), one_rpow, zero_rpow (by norm_num)]
      refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 4)
      norm_num [sum_range_succ, Nat.factorial]
  have c := chernoff h (f := fun _ u => 0.0574 * ray u ^ 2) (fun _ => (measurable_ray_chernoff.pow_const 2).const_mul _) hb (0.0574 * 37599)
  rw [← sum_mul, ← Nat.cast_sum, pairs_sum] at c
  refine le_trans (measure_mono fun ω hω => ?_) (c.trans (exp_le_half_pow 183 (by norm_num)))
  simp only [Set.mem_setOf_eq, ← mul_sum] at hω ⊢
  linarith

theorem exp_mul_le {a s : ℝ} (ha : 0 ≤ a) (s0 : 0 ≤ s) (s1 : s ≤ 1) : exp (a * s) ≤ 1 + a * s + s ^ 2 * exp a := by
  have e := fun x : ℝ => Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp x
  have r := ((hasSum_ite_eq 0 (1 : ℝ)).add (hasSum_ite_eq 1 (a * s))).add ((e a).mul_left (s ^ 2))
  refine hasSum_le (fun n => ?_) (e (a * s)) r
  have p : 0 ≤ s ^ 2 * (a ^ n / n.factorial) := by positivity
  rcases n with _ | _ | n
  · simp; positivity
  · simp; positivity
  · rw [if_neg (by omega), if_neg (by omega), add_zero, zero_add, mul_pow, mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one s0 s1 (by omega)) (by positivity)

theorem root_pos : 0 < root := by unfold root; positivity

/-- The moment of the error of one radius. -/
theorem pair_moment {a : ℝ} (A : ℕ) (ha : 0 ≤ a) (hA : a ≤ A) :
    ∫⁻ u, .ofReal (exp (a * min 1 (root / ray u))) ∂unit ≤ .ofReal (exp (A * (3 / 10 ^ 6) + 8.9 / 10 ^ 12 * 2.7182818286 ^ A)) := by
  set c := root ^ 2 / 2 with hc
  have c0 : 0 < c := by have := root_pos; positivity
  set K := a / (6 / 10 ^ 6) + exp a
  have K0 : 0 ≤ K := by positivity
  have ct : ContinuousOn (fun x : ℝ => 1 + a * (1.5 / 10 ^ 6) + K * (2 * c * (1 + c - x)⁻¹)) (Set.uIcc 0 1) := by
    refine continuousOn_const.add (continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_)))
    rw [Set.uIcc_of_le zero_le_one] at hx; linarith [hx.2]
  have ci : IntervalIntegrable (fun x : ℝ => (1 + c - x)⁻¹) volume 0 1 :=
    (ContinuousOn.inv₀ (by fun_prop) fun x hx => by rw [Set.uIcc_of_le zero_le_one] at hx; linarith [hx.2]).intervalIntegrable
  refine (lintegral_unit_le ct.intervalIntegrable (by fun_prop) (fun x hx => by
    have : 0 < 1 + c - x := by linarith [hx.2]
    positivity) fun u hu => ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have y0 : 0 < 1 - u.1 := by linarith [hu.2]
    have r2 : 2 * (1 - u.1) ≤ ray u ^ 2 := by rw [ray_sq hu]; linarith [log_le_sub_one_of_pos hu.1]
    have r0 : 0 < ray u := lt_of_le_of_ne (sqrt_nonneg _) fun z => by rw [← z] at r2; linarith
    set s := min 1 (root / ray u)
    have s0 : 0 ≤ s := le_min zero_le_one (div_pos root_pos r0).le
    have s1 : s ≤ 1 := min_le_left _ _
    have q : s ^ 2 ≤ 2 * c * (1 + c - u.1)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
      have a1 : s ^ 2 ≤ 1 := pow_le_one₀ s0 s1
      have a2 : s ^ 2 * ray u ^ 2 ≤ root ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ r0).1 (min_le_right _ _)) 2
      nlinarith [mul_le_mul_of_nonneg_left r2 (sq_nonneg s)]
    have l : a * s ≤ a * (1.5 / 10 ^ 6) + a / (6 / 10 ^ 6) * s ^ 2 := by
      have : s ≤ 1.5 / 10 ^ 6 + s ^ 2 / (6 / 10 ^ 6) := by
        rw [← sub_le_iff_le_add', le_div_iff₀ (by norm_num)]; nlinarith [sq_nonneg (s - 3 / 10 ^ 6)]
      calc _ ≤ a * (1.5 / 10 ^ 6 + s ^ 2 / (6 / 10 ^ 6)) := mul_le_mul_of_nonneg_left this ha
        _ = _ := by ring
    have := exp_mul_le ha s0 s1
    have := mul_le_mul_of_nonneg_left q K0
    simp only [K] at this ⊢
    nlinarith
  · rw [intervalIntegral.integral_add intervalIntegrable_const ((ci.const_mul _).const_mul _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹), integral_inv_of_pos (by linarith) (by linarith)]
    have lg : log ((1 + c - 0) / (1 + c - 1)) ≤ 43 * 0.6931471808 := by
      refine (log_le_log (div_pos (by linarith) (by linarith)) (show _ ≤ 2 ^ 43 by
        rw [div_le_iff₀ (by linarith), hc, root]; norm_num)).trans ?_
      rw [log_pow]; push_cast; linarith [log_two_lt_d9]
    have q : 2 * c * log ((1 + c - 0) / (1 + c - 1)) ≤ 8.9 / 10 ^ 12 :=
      (mul_le_mul_of_nonneg_left lg (by positivity)).trans (by rw [hc, root]; norm_num)
    have ea : exp a ≤ 2.7182818286 ^ A := by
      refine (exp_le_exp.2 hA).trans ?_
      rw [← mul_one (A : ℝ), exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _
    refine le_trans ?_ (add_one_le_exp _)
    have := mul_le_mul_of_nonneg_left q K0
    simp only [K, sub_zero, smul_eq_mul, one_mul] at this ⊢
    nlinarith

/-- A bound on the factor of an error at the length `m`. -/
def tier (m : ℕ) : ℕ := if m < 3 then 0 else if m = 3 then 24 else if m < 8 then 21 else if m < 36 then 15 else 7
def tierMoment (m : ℕ) : ℚ := if m < 3 then 0 else tier m * (3 / 10 ^ 6) + 8.9 / 10 ^ 12 * 2.7182818286 ^ tier m

theorem tier_sum : ∑ t : Fin 257, ((len t + 1) / 2 : ℕ) * tierMoment (len t) ≤ 1 := by decide +kernel

theorem tier_ge {m : ℕ} (h : 3 ≤ m) : 41.37 / √m ≤ tier m := by
  have k : ∀ (n : ℕ) (A : ℝ), n ≤ m → 0 < A → (41.37 / A) ^ 2 ≤ n → 41.37 / √m ≤ A := fun n A hn hA e => by
    have : 41.37 / A ≤ √m := le_sqrt_of_sq_le (e.trans (Nat.cast_le.2 hn))
    rw [div_le_iff₀ ((by positivity : (0 : ℝ) < 41.37 / A).trans_le this)]
    rw [div_le_iff₀ hA] at this; linarith
  unfold tier
  split_ifs with a b c d
  · omega
  · exact_mod_cast k 3 24 h (by norm_num) (by norm_num)
  · exact_mod_cast k 4 21 (by omega) (by norm_num) (by norm_num)
  · exact_mod_cast k 8 15 (by omega) (by norm_num) (by norm_num)
  · exact_mod_cast k 36 7 (by omega) (by norm_num) (by norm_num)

theorem nearZero_of (h : WordLaw) : NearZero := by
  haveI := h.1
  let a (t : Fin 257) : ℝ := if 3 ≤ len t then 121 / (4.5 / 10 ^ 6) * (2.83 / √(len t)) * root else 0
  have hb : ∀ t, ∫⁻ u, .ofReal (exp (a t * min 1 (root / ray u))) ∂unit ≤ .ofReal (exp (tierMoment (len t) : ℚ)) := fun t => by
    by_cases c : 3 ≤ len t
    · have := root_pos
      refine (pair_moment (tier (len t)) (by simp only [a, if_pos c]; positivity) (le_trans ?_ (tier_ge c))).trans_eq ?_
      · simp only [a, if_pos c]
        rw [mul_right_comm, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by rw [root]; norm_num) (sqrt_nonneg _)
      · rw [tierMoment, if_neg (by omega)]; push_cast; rfl
    · simp [a, c, tierMoment, show len t < 3 by omega]
  have c := chernoff h (f := fun t u => a t * min 1 (root / ray u))
    (fun _ => (measurable_const.min (measurable_const.div measurable_ray_chernoff)).const_mul _) hb 121
  have s := (Rat.cast_le (K := ℝ)).2 tier_sum
  rw [Rat.cast_sum] at s
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_one] at s
  refine le_trans (measure_mono fun ω hω => ?_) (c.trans (exp_le_half_pow 173 (by push_cast at s ⊢; linarith)))
  have e : ∑ t, ∑ j with 2 * j.val < len t, a t * min 1 (root / ray (ω t j)) = 121 / (4.5 / 10 ^ 6) * ∑ t, weight t (ω t) := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [a, weight, gap]
    split_ifs
    · simp only [mul_sum, mul_assoc]
    · simp
  simp only [Set.mem_setOf_eq] at hω ⊢
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  linarith

end Pingo.Scores.Twist
