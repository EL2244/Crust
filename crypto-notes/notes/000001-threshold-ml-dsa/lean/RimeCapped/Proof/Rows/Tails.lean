import RimeCapped.Proof.Rows.TailsMoments
/-! # The two Gaussian integrals of the costs, and the error of narrowing -/
noncomputable section
namespace RimeCapped.Rows
open Real MeasureTheory ProbabilityTheory Set Num

/-- A function that vanishes up to the place x is bounded through the weights at any place x' below it. -/
theorem tail_le {F G : ℝ → ℝ} {x x' : ℝ} (hx : x' ≤ x) (F0 : ∀ z, 0 ≤ F z) (Fx : ∀ u ≤ 0, F (u + x) = 0) (FG : ∀ u > 0, F (u + x) ≤ G u)
    (hG : IntegrableOn (fun u => G u * weight x' u) (Ioi 0)) :
    ∫ z, F z ∂gaussianReal 0 1 ≤ exp (-x ^ 2 / 2) / √(2 * π) * ∫ u in Ioi 0, G u * weight x' u := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_add_right_eq_self _ x, ← integral_const_mul,
    ← integral_indicator measurableSet_Ioi]
  refine integral_mono_of_nonneg (.of_forall fun u => smul_nonneg (gaussianPDFReal_nonneg _ _ _) (F0 _))
    ((integrable_indicator_iff measurableSet_Ioi).2 (hG.const_mul _)) (.of_forall fun u => ?_)
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · have hu' : 0 < u := hu
    have e : gaussianPDFReal 0 1 (u + x) = exp (-x ^ 2 / 2) / √(2 * π) * weight x u := by
      simp only [gaussianPDFReal, weight, NNReal.coe_one, mul_one, sub_zero]
      rw [div_mul_eq_mul_div, ← exp_add, div_eq_inv_mul (exp _)]; congr 2; ring
    simp only [indicator_of_mem hu, smul_eq_mul, e]
    rw [mul_assoc, mul_comm (weight x u)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul (FG u hu') (exp_le_exp.2 (by nlinarith)) (weight_pos _ _).le ((F0 _).trans (FG u hu'))
  · simp only [indicator_of_notMem hu, Fx u (not_lt.1 hu), smul_zero, le_refl]

theorem inv_sqrt_le : 1 / √(2 * π) ≤ 0.39894228040144 := by
  have := pi_gt_d20
  rw [div_le_iff₀ (by positivity), ← div_le_iff₀' (by norm_num)]
  exact le_sqrt_of_sq_le (by norm_num at this ⊢; linarith)
theorem bend_mono {y y' : ℝ} (h0 : 0 ≤ y) (h : y ≤ y') : exp (-y) - 1 + y ≤ exp (-y') - 1 + y' := by
  have a : exp (-y') = exp (-y) * exp (-(y' - y)) := by rw [← exp_add]; congr 1; ring
  have b := add_one_le_exp (-(y' - y))
  have c : exp (-y) ≤ 1 := exp_le_one_iff.2 (by linarith)
  nlinarith [exp_pos (-y), mul_le_mul_of_nonneg_left b (exp_pos (-y)).le]
theorem bend_integral {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) : IntegrableOn (fun u => (exp (-(b * u)) - 1 + b * u) * weight x u) (Ioi 0) ∧
    ∫ u in Ioi 0, (exp (-(b * u)) - 1 + b * u) * weight x u = moment 0 (x + b) - moment 0 x + b * moment 1 x := by
  have e : (fun u => (exp (-(b * u)) - 1 + b * u) * weight x u) =
      fun u => u ^ 0 * weight (x + b) u - u ^ 0 * weight x u + b * (u ^ 1 * weight x u) := by
    funext u
    have : weight (x + b) u = exp (-(b * u)) * weight x u := by unfold weight; rw [← exp_add]; congr 1; ring
    rw [this]; ring
  have i0 := integrable_moment (add_nonneg hx hb) 0
  have i1 := integrable_moment hx 0
  have i2 := (integrable_moment hx 1).const_mul b
  have i3 : IntegrableOn (fun u => u ^ 0 * weight (x + b) u - u ^ 0 * weight x u) (Ioi 0) := i0.sub i1
  rw [e]
  exact ⟨i3.add i2, by rw [integral_add i3 i2, integral_sub i0 i1, integral_const_mul]; rfl⟩

theorem tails : Tails := by
  intro κ v l a hζ ha a0 v0 x0
  have v0' : (0 : ℝ) < v := by exact_mod_cast v0
  have a0' : (0 : ℝ) ≤ a := by exact_mod_cast a0
  have x0' : (0 : ℝ) < placeDown v l := by exact_mod_cast x0
  obtain ⟨s, hs⟩ : ∃ s, s = √(256 * v / 255 : ℝ) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have s2 : s ^ 2 = 256 * v / 255 := by rw [hs]; exact sq_sqrt (by positivity)
  have sU : s ≤ slopeUp v := by have := sqrt_le_sqrtUp (256 * v / 255); push_cast at this; rwa [hs]
  have U0 : (0 : ℝ) < slopeUp v := s0.trans_le sU
  have xD : (placeDown v l : ℝ) ≤ (l - v / 2) / slopeUp v := by
    have : placeDown v l ≤ (l - v / 2) / slopeUp v := by
      rw [placeDown, Rat.mkRat_eq_div, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)]; exact Rat.floor_le _
    exact_mod_cast this
  have m0 : (0 : ℝ) < l - v / 2 := by have := (div_pos_iff_of_pos_right U0).1 (x0'.trans_le xD); exact this
  obtain ⟨x, hx⟩ : ∃ x, x = (l - v / 2) / s := ⟨_, rfl⟩
  have xx : (placeDown v l : ℝ) ≤ x := xD.trans (by rw [hx]; exact div_le_div_of_nonneg_left m0.le s0 sU)
  have wide : ∀ u, κ.wide (exp l) √v (u + x) = s * u := fun u => by
    have : √(v : ℝ) / √(1 - 1 / 2 ^ 8) = s := by rw [hs, ← sqrt_div v0'.le]; congr 1; ring
    rw [Choice.wide, hζ, log_exp, sq_sqrt v0'.le, mul_div_right_comm, this, hx]; field_simp; ring
  have dens : exp (-x ^ 2 / 2) / √(2 * π) ≤ densityUp v l := by
    have e : -x ^ 2 / 2 = ((-((l - v / 2) ^ 2 * 255 / (512 * v)) : ℚ) : ℝ) := by rw [hx, div_pow, s2]; push_cast; field_simp; ring
    have h := exp_le_expUp (x := -((l - v / 2) ^ 2 * 255 / (512 * v))) (lt_of_le_of_lt (neg_nonpos.2 (by positivity)) (by positivity))
    rw [densityUp, Rat.cast_mul, e, div_eq_mul_one_div]
    exact mul_le_mul h (inv_sqrt_le.trans_eq (by norm_num)) (by positivity) ((exp_pos _).le.trans h)
  have D0 : (0 : ℝ) ≤ densityUp v l := le_trans (by positivity) dens
  obtain ⟨t0, lo, hi⟩ := moment_one_le x0
  constructor
  · have h := tail_le (F := fun z => max (κ.wide (exp l) √v z) 0) (G := fun u => slopeUp v * u ^ 1) xx (fun _ => le_max_right _ _)
      (fun u hu => by rw [wide]; exact max_eq_right (by nlinarith)) (fun u hu => by rw [wide]; exact max_le (by nlinarith) (by positivity))
      (by simp only [mul_assoc]; exact (integrable_moment x0'.le 1).const_mul (slopeUp v : ℝ))
    simp only [mul_assoc, integral_const_mul] at h
    refine h.trans (le_trans ?_ (by simp only [plusUp, fix_eq]; exact Rat.cast_le.2 (le_up _)))
    push_cast
    rw [mul_comm (slopeUp v : ℝ) (densityUp v l), mul_assoc (densityUp v l : ℝ)]
    exact mul_le_mul dens (mul_le_mul_of_nonneg_left hi U0.le) (mul_nonneg U0.le (moment_nonneg _ _)) D0
  · have b0 : (0 : ℝ) ≤ a * slopeUp v := by positivity
    obtain ⟨bi, be⟩ := bend_integral x0'.le b0
    have pos : ∀ y : ℝ, 0 ≤ exp (-y) - 1 + y := fun y => by linarith [add_one_le_exp (-y)]
    have h := tail_le (F := fun z => let y := κ.wide (exp l) √v z; if 0 < y then exp (-κ.a * y) - 1 + κ.a * y else 0) xx
      (fun z => by dsimp only; split_ifs; exacts [by rw [neg_mul]; exact pos _, le_rfl])
      (fun u hu => by dsimp only; rw [wide, if_neg (by nlinarith)])
      (fun u hu => by
        dsimp only; rw [wide, if_pos (by positivity), ha, neg_mul]
        exact bend_mono (by positivity) (by rw [mul_assoc]; gcongr)) bi
    have I0 : 0 ≤ ∫ u in Ioi 0, (exp (-(a * slopeUp v * u : ℝ)) - 1 + a * slopeUp v * u) * weight (placeDown v l) u :=
      setIntegral_nonneg measurableSet_Ioi fun u _ => mul_nonneg (pos _) (weight_pos _ _).le
    refine h.trans (le_trans ?_ (by simp only [bendUp, fix_eq]; exact Rat.cast_le.2 (le_up _)))
    have z := moment_zero_le (x := placeDown v l + a * slopeUp v) (by exact_mod_cast add_pos_of_pos_of_nonneg x0' b0)
    push_cast at z ⊢
    refine mul_le_mul dens ?_ I0 D0
    rw [be, sub_div, mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hi b0]

/-- The normal tail beyond 6.875 on both sides. -/
theorem two_tails : (gaussianReal 0 1).real {z : ℝ | 6.875 < |z|} ≤ 1 / 2 ^ 37 := by
  have one : ∫ z, (Ioi (6.875 : ℝ)).indicator 1 z ∂gaussianReal 0 1 ≤ (1 / 2 ^ 38 : ℝ) := by
    have h := tail_le (F := (Ioi (6.875 : ℝ)).indicator 1) (G := fun u => u ^ 0) (x := 6.875) le_rfl
      (fun z => indicator_nonneg (fun _ _ => zero_le_one) z) (fun u hu => indicator_of_notMem (by simpa using hu) _)
      (fun u _ => by simpa using indicator_le_self' (f := (1 : ℝ → ℝ)) (fun _ _ => zero_le_one) (u + 6.875)) (integrable_moment (by norm_num) 0)
    have e : exp (-(6.875 : ℝ) ^ 2 / 2) ≤ 6e-11 :=
      (exp_le_of_le (x := -23.6328125) (by norm_num) (by norm_num)).trans
        (((Rat.cast_le (K := ℝ)).2 (by decide +kernel : expUp (-23.6328125) ≤ 6e-11)).trans_eq (by norm_num))
    refine h.trans ?_
    rw [div_eq_mul_one_div]
    refine (mul_le_mul (mul_le_mul e inv_sqrt_le (by positivity) (by norm_num)) (moment_zero_le_inv (by norm_num)) (moment_nonneg _ _)
      (by norm_num)).trans (by norm_num)
  rw [integral_indicator_one measurableSet_Ioi] at one
  have neg : (gaussianReal 0 1).real (Neg.neg ⁻¹' Ioi (6.875 : ℝ)) = (gaussianReal 0 1).real (Ioi (6.875 : ℝ)) := by
    rw [← map_measureReal_apply measurable_neg measurableSet_Ioi]
    have := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at this
    exact congrArg (fun μ : Measure ℝ => μ.real (Ioi 6.875)) this
  have sub : {z : ℝ | 6.875 < |z|} ⊆ Ioi 6.875 ∪ Neg.neg ⁻¹' Ioi 6.875 := fun z hz =>
    (lt_abs.1 (show (6.875 : ℝ) < |z| from hz)).elim (fun h => Or.inl h) fun h => Or.inr h
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  rw [neg]; linarith

theorem narrow : Narrow := by
  intro r n f
  have root : √(1 / 2 ^ 8 : ℝ) = 1 / 16 := by rw [show (1 / 2 ^ 8 : ℝ) = (1 / 16) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have e : (r.choice n f).narrow = (1 / 2 ^ 1500 * exp (0.14 * 110 ^ 2 / (2 * (1 - 0.14))) +
      (1 + 1 / 2 ^ 1500) * (gaussianReal 0 1).real {z : ℝ | 110 * √(1 / 2 ^ 8) < |z|}) / √(1 / 2 ^ 8) := rfl
  rw [e, root, show (110 * (1 / 16) : ℝ) = 6.875 by norm_num]
  have g : exp (0.14 * 110 ^ 2 / (2 * (1 - 0.14))) ≤ 2 ^ 1422 := by
    have := log_two_gt_d9
    rw [← exp_log (by positivity : (0 : ℝ) < 2 ^ 1422), log_pow]
    exact exp_le_exp.2 (by norm_num; linarith)
  have s : (1 / 2 ^ 1500 : ℝ) * 2 ^ 1422 = 1 / 2 ^ 78 := by
    rw [show 1500 = 78 + 1422 from rfl, pow_add]
    have : (2 : ℝ) ^ 1422 ≠ 0 := by positivity
    generalize (2 : ℝ) ^ 1422 = y at *
    field_simp
  have c : (1 / 2 ^ 1500 : ℝ) ≤ 1 / 2 ^ 1 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have c0 : (0 : ℝ) ≤ 1 / 2 ^ 1500 := by positivity
  have a := mul_le_mul_of_nonneg_left g c0
  rw [s] at a
  have T := two_tails
  have T0 : 0 ≤ (gaussianReal 0 1).real {z : ℝ | 6.875 < |z|} := measureReal_nonneg
  have E0 := (exp_pos (0.14 * 110 ^ 2 / (2 * (1 - 0.14)))).le
  generalize (1 / 2 ^ 1500 : ℝ) = ε at *
  generalize exp (0.14 * 110 ^ 2 / (2 * (1 - 0.14))) = E at *
  generalize (gaussianReal 0 1).real {z : ℝ | 6.875 < |z|} = w at *
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [mul_le_mul c T T0 (by norm_num)]
end RimeCapped.Rows
