import LowerBounds.Reject.Hidden.Witness.Basic
/-! # Controls: a wide period, and directions that are not orthogonal -/
noncomputable section
namespace LowerBounds.Reject.Hidden.Witness
open MeasureTheory ProbabilityTheory Real Set
open Gauss (hell phi)
open scoped ENNReal RealInnerProductSpace

/-- A square wave of period 1. -/
def g (t : ℝ) : ℝ≥0∞ := if t - ⌈t⌉ + 1 ≤ 1 / 2 then 2 else 0

theorem g_meas : Measurable g :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const

theorem g_add (t : ℝ) (n : ℤ) : g (t + n) = g t := by
  simp only [g, Int.ceil_add_intCast]; push_cast; rw [add_sub_add_right_eq_sub]

theorem g_on {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : g t = if t ≤ 1 / 2 then 2 else 0 := by
  have c : ⌈t⌉ = 1 := Int.ceil_eq_iff.2 ⟨by simpa using h0, by simpa using h1⟩
  simp [g, c]

theorem g_le (t : ℝ) : g t ≤ 2 := by unfold g; split_ifs <;> simp

theorem g_mean (a : ℝ) : ∫⁻ y in Ioc (0 : ℝ) 1, g (y + a) = 1 := by
  have h := (isAddFundamentalDomain_Ioc (T := (1 : ℝ)) one_pos 0).setLIntegral_eq
    (isAddFundamentalDomain_Ioc (T := (1 : ℝ)) one_pos (-a)) (fun y => g (y + a)) (by
      rintro ⟨_, n, rfl⟩ x
      have : ((n • (1 : ℝ)) + x) + a = (x + a) + n := by simp; ring
      show g ((n • (1 : ℝ)) + x + a) = g (x + a)
      rw [this, g_add])
  rw [zero_add] at h
  rw [h, setLIntegral_congr_fun (g := (Ioc (-a) (-a + 1 / 2)).indicator fun _ => 2) measurableSet_Ioc fun x hx => ?_,
    lintegral_indicator measurableSet_Ioc, setLIntegral_const, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioc_right (by linarith)), Real.volume_Ioc]
  · rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  · show g (x + a) = _
    rw [g_on (by linarith [hx.1]) (by linarith [hx.2])]
    by_cases h2 : x + a ≤ 1 / 2
    · rw [if_pos h2, indicator_of_mem (show x ∈ Ioc (-a) (-a + 1 / 2) from ⟨hx.1, by linarith⟩)]
    · rw [if_neg h2, indicator_of_notMem (fun h' => h2 (by linarith [h'.2]))]

variable {d : ℕ} (v k : Space d)

/-- Two directions, `k` and `k + v/16`. The pattern reads the difference, so it has the period 16 along `v`. -/
def two : Pattern d where
  m := 2
  dual := ![k, k + (1 / 16 : ℝ) • v]
  shape x := g (x 1 - x 0 + 1 / 4)
  measurable := g_meas.comp (by fun_prop)
  periodic x n := by
    have : (x + fun j => (n j : ℝ)) 1 - (x + fun j => (n j : ℝ)) 0 + 1 / 4 = (x 1 - x 0 + 1 / 4) + ((n 1 - n 0 : ℤ) : ℝ) := by
      simp only [Pi.add_apply]; push_cast; ring
    rw [this, g_add]
  mean_one := by
    have S : {x : Fin 2 → ℝ | ∀ j, x j ∈ Ioc 0 1} = pi univ fun _ => Ioc 0 1 := by ext; simp [Set.mem_pi]
    have mf : Measurable fun p : ℝ × ℝ => g (p.2 - p.1 + 1 / 4) := g_meas.comp (by fun_prop)
    rw [S, volume_pi, Measure.restrict_pi_pi]
    refine ((measurePreserving_finTwoArrow (volume.restrict (Ioc (0 : ℝ) 1))).lintegral_comp mf).trans ?_
    rw [lintegral_prod _ mf.aemeasurable]
    have : ∀ x : ℝ, ∫⁻ y in Ioc (0 : ℝ) 1, g (y - x + 1 / 4) = 1 := fun x => by
      refine Eq.trans (lintegral_congr fun y => ?_) (g_mean (1 / 4 - x))
      congr 1; ring
    simp only [this]
    simp

theorem two_val (z : Space d) : (two v k).val z = g (⟪v, z⟫ / 16 + 1 / 4) := by
  show g (⟪k + (1 / 16 : ℝ) • v, z⟫ - ⟪k, z⟫ + 1 / 4) = _
  rw [inner_add_left, real_inner_smul_left]; congr 1; ring

theorem tail3 : gaussianReal 0 1 (Ioi 3) ≤ ENNReal.ofReal 0.02 := by
  refine (Gauss.tail_zero 3 (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
  have p : phi 3 ≤ 1 / 2.7 ^ 4 := by
    rw [Gauss.phi_eq]
    refine (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith [pi_gt_three])))).trans ?_
    refine (exp_le_exp.2 (show (-3 ^ 2 / 2 : ℝ) ≤ -((4 : ℕ) * 1) by norm_num)).trans ?_
    rw [exp_neg, exp_nat_mul, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have l : phi 3 / Gauss.level 3 ≤ phi 3 := div_le_self (Gauss.phi_pos _).le (by norm_num [Gauss.level])
  have q : (1 / 2.7 ^ 4 : ℝ) ≤ 0.02 := by norm_num
  linarith

theorem symm_tail (K : ℝ) : gaussianReal 0 1 (Iio (-K)) = gaussianReal 0 1 (Ioi K) := by
  conv_lhs => rw [← neg_zero, ← gaussianReal_map_neg, Measure.map_apply (by fun_prop) measurableSet_Iio]
  congr 1; ext y; simp

theorem mid : ENNReal.ofReal 0.96 ≤ gaussianReal 0 1 (Icc (-3) 3) := by
  have u : (univ : Set ℝ) ⊆ Icc (-3) 3 ∪ (Iio (-3) ∪ Ioi 3) := fun x _ => by
    by_cases a : x < -3
    · exact .inr (.inl a)
    by_cases b : 3 < x
    · exact .inr (.inr b)
    exact .inl ⟨not_lt.1 a, not_lt.1 b⟩
  have h := (measure_mono (μ := gaussianReal 0 1) u).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add ((symm_tail 3).trans_le tail3) tail3))))
  rw [measure_univ, ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at h
  have e : (1 : ℝ≥0∞) = ENNReal.ofReal 0.96 + ENNReal.ofReal (0.02 + 0.02) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [e] at h
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h

/-- **Control.** With the period 16 along the shift, a test meets the error `2^-64` at `M = 1.6`, where `M^17` is under 3,000. -/
theorem two_meets (hv : ‖v‖ = 1) : ∃ t : Test d,
    t.error 0.0836 1.6 (mix (Measure.dirac ()) fun _ => two v k) ≤ ENNReal.ofReal (1 / 2 ^ 64) := by
  set G := mix (Measure.dirac ()) fun _ : Unit => two v k
  have eG : G = fun z => (two v k).val z / blur (two v k).val 1 0 := funext fun z => lintegral_dirac _ _
  have hZ : ENNReal.ofReal 1.92 ≤ blur (two v k).val 1 0 := by
    have m : Measurable fun x : ℝ => g (x / 16 + 1 / 4) := g_meas.comp (by fun_prop)
    have : blur (two v k).val 1 0 = ∫⁻ x, g (x / 16 + 1 / 4) ∂gaussianReal 0 1 := by
      rw [← lintegral_proj v hv m]; simp only [blur, zero_add, one_smul, two_val]
    rw [this]
    refine le_trans ?_ (setLIntegral_le_lintegral (Icc (-3) 3) _)
    rw [setLIntegral_congr_fun (g := fun _ => 2) measurableSet_Icc fun x hx => ?_, setLIntegral_const]
    · refine le_trans ?_ (mul_le_mul_right mid _)
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    · show g (x / 16 + 1 / 4) = 2
      rw [g_on (by linarith [hx.1]) (by linarith [hx.2]), if_pos (by linarith [hx.2])]
  have hG : ∀ z, (G z).toReal ≤ 1.042 := fun z => by
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
    have : (two v k).val z ≤ ENNReal.ofReal 2 := by rw [two_val]; simpa using g_le _
    rw [eG]
    refine (ENNReal.div_le_div this hZ).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have mG : Measurable fun z => (G z).toReal := by
    rw [eG]; exact ((measurable_val _).div measurable_const).ennreal_toReal
  refine ⟨under v hv 0.0836 1.6 (by norm_num) _ mG fun _ => ENNReal.toReal_nonneg, ?_⟩
  have point : ∀ z, ENNReal.ofReal (hell (1.6 * min 1 ((G z).toReal / (1.6 * tilt 0.0836 ⟪v, z⟫)) * tilt 0.0836 ⟪v, z⟫) (G z).toReal) ≤
      (Iio (-10)).indicator (fun _ => ENNReal.ofReal 2.003) ⟪v, z⟫ := fun z => by
    rw [kept (by norm_num) (show 0 < tilt 0.0836 _ from exp_pos _)]
    have h0 : 0 ≤ tilt 0.0836 ⟪v, z⟫ := (exp_pos _).le
    by_cases hz : ⟪v, z⟫ ∈ Iio (-10 : ℝ)
    · rw [indicator_of_mem hz]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ ((hG z).trans (by norm_num)))
      have a := sqrt_le_sqrt (min_le_right (1.6 * tilt 0.0836 ⟪v, z⟫) (G z).toReal)
      have b := sq_sqrt (ENNReal.toReal_nonneg (a := G z))
      have c := sqrt_nonneg (min (1.6 * tilt 0.0836 ⟪v, z⟫) (G z).toReal)
      unfold hell; nlinarith
    · have hz' : -10 ≤ ⟪v, z⟫ := not_lt.1 hz
      by_cases h4 : -4 < ⟪v, z⟫
      · have e : 0.662 ≤ tilt 0.0836 ⟪v, z⟫ := le_trans (by nlinarith) (add_one_le_exp _)
        rw [min_eq_right (by linarith [hG z])]; simp [hell]
      · have z0 : (G z).toReal = 0 := by
          have : g (⟪v, z⟫ / 16 + 1 / 4) = 0 := by
            rw [← g_add _ 1]; push_cast
            rw [g_on (by linarith) (by linarith [not_lt.1 h4]), if_neg (by linarith)]
          rw [eG]; simp only [two_val, this]; simp
        rw [min_eq_right (by rw [z0]; positivity)]; simp [hell]
  refine (lintegral_mono point).trans ?_
  rw [lintegral_proj v hv (measurable_const.indicator measurableSet_Iio), lintegral_indicator_const measurableSet_Iio]
  refine (mul_le_mul_right ((symm_tail 10).trans_le (Gauss.tail_zero 10 (by norm_num))) _).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have p : phi 10 ≤ 1 / 2.7 ^ 50 := by
    rw [Gauss.phi_eq, show (-10 ^ 2 / 2 : ℝ) = -((50 : ℕ) * 1) by norm_num, exp_neg, exp_nat_mul, one_div]
    refine (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith [pi_gt_three])))).trans ?_
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have l : phi 10 / Gauss.level 10 ≤ phi 10 := div_le_self (Gauss.phi_pos _).le (by norm_num [Gauss.level])
  have q : (2.003 : ℝ) * (1 / 2.7 ^ 50) ≤ 1 / 2 ^ 64 := by norm_num
  linarith

/-- **Control.** Short periods along independent directions do not suffice: `Attempts17` needs them orthogonal. -/
theorem orthogonal_needed : ¬ ∀ (d : ℕ) (t : Test d) (P : Pattern d) (M : ℝ), 0 < M → P.m ≤ 2816 →
    LinearIndependent ℝ P.dual → (∀ j, 1 / 0.0236 ≤ ‖P.dual j‖) →
    t.error 0.0836 M (mix (Measure.dirac ()) fun _ => P) ≤ ENNReal.ofReal (1 / 2 ^ 64) → 60000 ≤ M ^ 17 := by
  intro h
  let v : Space 2 := EuclideanSpace.single 0 1
  let w : Space 2 := EuclideanSpace.single 1 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hw : ‖w‖ = 1 := by simp [w]
  have hk : ‖(43 : ℝ) • w‖ = 43 := by rw [norm_smul, hw]; norm_num
  obtain ⟨t, ht⟩ := two_meets v ((43 : ℝ) • w) hv
  have := h 2 t (two v ((43 : ℝ) • w)) 1.6 (by norm_num) (by show 2 ≤ 2816; norm_num) ?_ ?_ ht
  · norm_num at this
  · show LinearIndependent ℝ ![(43 : ℝ) • w, (43 : ℝ) • w + (1 / 16 : ℝ) • v]
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h0 := congrArg (fun x : Space 2 => x 0) hab
    have h1 := congrArg (fun x : Space 2 => x 1) hab
    simp [v, w] at h0 h1
    subst h0
    simpa using h1
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show 1 / 0.0236 ≤ ‖(43 : ℝ) • w‖
      rw [hk]; norm_num
    · show 1 / 0.0236 ≤ ‖(43 : ℝ) • w + (1 / 16 : ℝ) • v‖
      have a := norm_sub_le ((43 : ℝ) • w + (1 / 16 : ℝ) • v) ((1 / 16 : ℝ) • v)
      rw [add_sub_cancel_right, hk, norm_smul, hv] at a
      norm_num at a ⊢
      linarith

/-- One direction with the period 16. -/
def one : Pattern d where
  m := 1
  dual _ := (1 / 16 : ℝ) • v
  shape x := g (x 0 + 1 / 4)
  measurable := g_meas.comp (by fun_prop)
  periodic x n := by
    have : (x + fun j => (n j : ℝ)) 0 + 1 / 4 = (x 0 + 1 / 4) + ((n 0 : ℤ) : ℝ) := by
      simp only [Pi.add_apply]; ring
    rw [this, g_add]
  mean_one := by
    have S : {x : Fin 1 → ℝ | ∀ j, x j ∈ Ioc 0 1} = pi univ fun _ => Ioc 0 1 := by ext; simp [Set.mem_pi]
    have mf : Measurable fun y : ℝ => g (y + 1 / 4) := g_meas.comp (by fun_prop)
    haveI : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    rw [S, volume_pi, Measure.restrict_pi_pi]
    exact ((measurePreserving_eval (fun _ : Fin 1 => volume.restrict (Ioc (0 : ℝ) 1)) 0).lintegral_comp mf).trans (g_mean _)

theorem one_val : (one v).val = (two v 0).val := funext fun z => by
  rw [two_val]
  show g (⟪(1 / 16 : ℝ) • v, z⟫ + 1 / 4) = _
  rw [real_inner_smul_left]; congr 1; ring

/-- **Control.** With the period 16 in place of 0.1, one direction gives `M^17` under 3,000. -/
theorem narrow_needed : ¬ ∀ (d : ℕ) (t : Test d) (P : Pattern d) (M : ℝ), 0 < M → P.m ≤ 2816 → P.Narrow 16 →
    t.error 0.0836 M (mix (Measure.dirac ()) fun _ => P) ≤ ENNReal.ofReal (1 / 2 ^ 64) → 3000 ≤ M ^ 17 := by
  intro h
  let v : Space 1 := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  obtain ⟨t, ht⟩ := two_meets v 0 hv
  have e : (mix (Measure.dirac ()) fun _ : Unit => one v) = mix (Measure.dirac ()) fun _ : Unit => two v 0 := by
    funext z; simp only [mix, one_val]
  have := h 1 t (one v) 1.6 (by norm_num) (by show 1 ≤ 2816; norm_num)
    ⟨fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij, fun _ => by
      show 1 / 16 ≤ ‖(1 / 16 : ℝ) • v‖
      rw [norm_smul, hv]; norm_num⟩ (e ▸ ht)
  norm_num at this

end LowerBounds.Reject.Hidden.Witness
