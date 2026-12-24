import Ml87.Glaze.Groups.Proof.Figures.Figured
import Ml87.Glaze.Groups.Proof.Figures.Pieces
-- A copy of `Ml87.Glaze.Joined.Proof.Figures.Sound` for keys on small groups.
/-! # The check of a row is sound -/
noncomputable section
namespace Glaze.Game.Joined.Qty
open MeasureTheory ProbabilityTheory Real Finset Glaze.Proof.Table Pingo.Scores.Proof Glaze.Game.Qty

theorem le_exUp {x : ℝ} {q : ℚ} (h : x ≤ q) : exp x ≤ exUp q := by
  rw [exUp]
  split_ifs with c
  · exact exp_le_expUp h c
  · have : x ≤ (⌈q⌉.toNat : ℕ) := h.trans (by exact_mod_cast (Int.le_ceil q).trans (Int.cast_le.2 (Int.self_le_toNat _)))
    push_cast
    exact (exp_le_exp.2 this).trans ((Prem.exp_nat_le _).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _))
theorem logLo_le {x : ℚ} (h : |(x : ℝ)| < 1) : (logLo x : ℝ) ≤ log (1 + x) := by
  have a := (abs_le.1 (abs_log_sub_add_sum_range_le (x := -(x : ℝ)) (by rwa [abs_neg]) 8)).1
  rw [abs_neg, sub_neg_eq_add] at a
  rw [logLo, Check.series]; push_cast; linarith
variable {L : Line}
theorem spread_le (hL : L ∈ lines) (h : ℕ) {s : ℚ} (s0 : -100 ≤ s) (s1 : s ≤ 200) (o : s ≤ 0 ∨ 1 ≤ s) : spread L h s ≤ spreadUp L h s := by
  obtain ⟨t0, t1⟩ := Check.t_mem L
  obtain ⟨c0, c1⟩ := Check.Ct_mem hL
  have z := Check.tOf_nonneg L
  have u : (Check.tOf L lnHi : ℝ) ≤ 1 / 1600 := by simpa using (Rat.cast_le (K := ℝ)).2 ((by decide +kernel : ∀ L ∈ lines, Check.tOf L lnHi ≤ 1 / 1600) L hL)
  have B0 : 0 ≤ L.B := by linarith [(facts hL).B.1]
  have B1 := pow_le_pow_left₀ B0 (Check.B_mem hL).2 2
  have s0' : (-100 : ℝ) ≤ s := by exact_mod_cast s0
  have s1' : (s : ℝ) ≤ 200 := by exact_mod_cast s1
  have q : (0 : ℝ) ≤ s ^ 2 - s := by
    rcases o with o | o
    · have : (s : ℝ) ≤ 0 := by exact_mod_cast o
      nlinarith
    · have : (1 : ℝ) ≤ s := by exact_mod_cast o
      nlinarith
  have v : Prem.s2 ≤ 2⁻¹ ^ 28 + 2⁻¹ ^ 70 := by
    have := pow_le_pow_left₀ unit_pos.le Prem.Grid.unit_mem.2 2
    rw [Prem.s2]; norm_num at this ⊢; linarith
  have key (x y : ℚ) (hx : (x : ℝ) ≤ s * L.t) (x0 : |(x : ℝ)| ≤ 1 / 8) (hy : s * L.Ct ≤ y) : spread L h s ≤
      (h * (y - 257 / 2 * logLo x + s ^ 2 * Check.lenOf L lnHi ^ 2 / (2 * (1 + x)) + (2⁻¹ ^ 28 + 2⁻¹ ^ 70) * (s ^ 2 - s) / 2) : ℚ) := by
    have a := abs_le.1 x0
    have l := (logLo_le (x := x) (by linarith)).trans (log_le_log (by linarith [a.1]) (add_le_add_right hx 1))
    have d : s ^ 2 * L.B ^ 2 / (2 * (1 + s * L.t)) ≤ s ^ 2 * Check.lenOf L lnHi ^ 2 / (2 * (1 + x)) := by
      have : (0 : ℝ) < 1 + x := by linarith [a.1]
      gcongr
    rw [spread, logMgf]; push_cast
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right v q]) h.cast_nonneg
  rw [spreadUp]
  split_ifs with c
  · have c : (0 : ℝ) ≤ s := by exact_mod_cast c
    exact key _ _ (by push_cast; gcongr) (by push_cast; rw [abs_of_nonneg (by positivity)]; nlinarith) (by push_cast; gcongr)
  · have c : (s : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 c).le
    exact key _ _ (by push_cast; nlinarith) (by push_cast; rw [abs_of_nonpos (by nlinarith)]; nlinarith) (by push_cast; nlinarith)

/-! ## The transform of the covering measure -/
variable {b' τ : ℝ} {H : ℕ → ℝ → ℝ} {a : ℝ} {p b c t : ℚ}
theorem cover_transform (hH : Majors b b' τ c H) (ha : a ≤ p) (t0 : 0 ≤ t) (b0 : 0 ≤ b) (tb : t * b ≤ 17) (w : ℝ) :
    ‖∫ y : ℝ, Complex.exp (((t : ℝ) + w * Complex.I) * y) ∂cover a b c H‖ ≤ factorUp p b c t * ‖transformOf (shape H) (((t : ℝ) + w * Complex.I) * (b : ℝ))‖ + rareUp (p - c) b t ∧
      0 ≤ factorUp p b c t ∧ 0 ≤ rareUp (p - c) b t := by
  have t0' : (0 : ℝ) ≤ t := by exact_mod_cast t0
  have z0 : (0 : ℝ) ≤ t * b := by exact_mod_cast mul_nonneg t0 b0
  have z1 : (t * b : ℝ) ≤ 17 := by exact_mod_cast tb
  have := hH.prob; have ms := measurable_smear b
  have m : ∫ x, exp (t * smear b x) ∂wait ≤ smearUp (t * b) := by
    rw [(smear_mgf z0 z1).2]
    refine le_ru' ?_
    have := le_exUp (x := 23.6 / 2 ^ 14 * 0.7072 * (t * b)) (q := 23.6 / 2 ^ 14 * 0.7072 * (t * b)) (by push_cast; rfl)
    generalize exUp _ = u at *
    push_cast
    exact div_le_div_of_nonneg_right this (by linarith)
  have m0 : 0 ≤ ∫ x, exp (t * smear b x) ∂wait := integral_nonneg fun _ => (exp_pos _).le
  have k1 : (2 : ℝ) ^ (-21.5 : ℝ) ≤ 3.38 / 10 ^ 7 := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [← rpow_natCast, ← rpow_mul zero_le_two, show (-21.5 * (2 : ℕ) : ℝ) = -(43 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
    norm_num
  have k2 : (2 : ℝ) ^ (-169.9 : ℝ) ≤ 2⁻¹ ^ 169 := by
    rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have f : (1 + (2 : ℝ) ^ (-21.5 : ℝ)) * (exp (t * (a - c)) * ∫ x, exp (t * smear b x) ∂wait) ≤ factorUp p b c t := by
    refine le_ru' ?_
    have := le_exUp (x := t * (a - c)) (q := t * (p - c)) (by push_cast; gcongr)
    generalize exUp _ = u at *
    generalize smearUp _ = v at *
    push_cast
    rw [mul_assoc]
    exact mul_le_mul (by linarith) (mul_le_mul this m m0 ((exp_pos _).le.trans this)) (by positivity) (by positivity)
  have r : (2 : ℝ) ^ (-169.9 : ℝ) * ∫ y, exp (t * y) ∂odd (a - c) b ≤ rareUp (p - c) b t := by
    refine le_ru' ?_
    have := le_exUp (x := t * (a - c + (23.6 * (1 + 2⁻¹ ^ 16) * b + 0.18))) (q := t * (p - c + (23.6 * (1 + 2⁻¹ ^ 16) * b + 0.18))) (by push_cast; gcongr)
    generalize exUp _ = u at *
    generalize smearUp _ = v at *
    rw [odd, integral_map (by fun_prop) (by fun_prop), Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, mul_assoc _ (u : ℝ)]
    simp only [mul_add (t : ℝ) _ (smear b _), exp_add _ (t * smear b _), integral_const_mul]
    exact mul_le_mul k2 (mul_le_mul this m m0 ((exp_pos _).le.trans this)) (by positivity) (by positivity)
  refine ⟨?_, Rat.cast_nonneg.1 (le_trans (by positivity) f), Rat.cast_nonneg.1 (le_trans (mul_nonneg (by positivity) (integral_nonneg fun _ => (exp_pos _).le)) r)⟩
  have n1 : (1 + 2 ^ (-21.5 : ℝ) : ENNReal) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, two_rpow_ne_top _⟩
  have u (s : ℂ) : ∫ y : ℝ, Complex.exp (s * y) ∂usual (a - c) b H =
      Complex.exp (s * (a - c : ℝ)) * (transformOf (shape H) (s * (b : ℝ)) * ∫ x : ℝ, Complex.exp (s * smear b x) ∂wait) := by
    rw [usual, integral_map (by fun_prop) (by fun_prop), transformOf, ← integral_prod_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [← Complex.exp_add]; push_cast; congr 1; ring
  rw [cover, integral_add_measure ((integrable_cexp (hH.usual _ z0 z1) w).smul_measure n1) ((integrable_cexp (integrable_odd _ z0 z1) w).smul_measure (two_rpow_ne_top _)),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_add ENNReal.one_ne_top (two_rpow_ne_top _), ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, u]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_mul, norm_mul, norm_exp_line, Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right f (norm_nonneg _))
    rw [mul_assoc, mul_assoc, mul_comm (∫ x, exp (t * smear b x) ∂wait)]
    gcongr
    exact (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_exp_line])
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (norm_transform ..) (by positivity)).trans r
theorem le_coverUp (hH : Majors b b' τ c H) (ha : a ≤ p) (t0 : 0 ≤ t) (b0 : 0 ≤ b) (tb : t * b ≤ 17) {v : ℚ} (hv : ∫ y, exp (t * b * y) ∂shape H ≤ v) :
    mgf (cover a b c H) t ≤ coverUp p b c t v := by
  obtain ⟨c1, f0, -⟩ := cover_transform hH ha t0 b0 tb 0
  have e : ∫ y : ℝ, Complex.exp (((t : ℝ) + (0 : ℝ) * Complex.I) * y) ∂cover a b c H = (mgf (cover a b c H) t : ℝ) := by
    rw [mgf, ← integral_complex_ofReal]; simp
  rw [e, show (((t : ℝ) + (0 : ℝ) * Complex.I) * (b : ℝ) : ℂ) = (t * b : ℝ) by simp, transform_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (mgf_nonneg ..), Real.norm_of_nonneg (integral_nonneg fun _ => (exp_pos _).le)] at c1
  refine le_ru' (c1.trans ?_)
  rw [Rat.cast_add, Rat.cast_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hv (Rat.cast_nonneg.2 f0)) _
theorem Tabled.chord {μ : Measure ℝ} {T : List ℕ} (h : Tabled μ T) {u : ℝ} {a : ℕ} (ha : 0 < a ∧ a ≤ 1340) (u0 : 0 ≤ u) (hu : u ≤ a / 243) (o : 1 ≤ realUp (scaled T) a) :
    ∫ y, exp (u * y) ∂μ ≤ realUp (scaled T) a := by
  have s := realUp_spec h ha.2
  have := h.prob
  have o : (1 : ℝ) ≤ realUp (scaled T) a := by exact_mod_cast o
  have a0 : (0 : ℝ) < a / 243 := by have := ha.1; positivity
  generalize (a / 243 : ℝ) = z at *
  have θ : u / z ≤ 1 := (div_le_one a0).2 hu
  have i : Integrable (fun y => exp (z * y)) μ := h.integrable (by fun_prop)
  refine (integral_mono (g := fun y => (1 - u / z) + u / z * exp (z * y)) (h.integrable (by fun_prop)) ((integrable_const _).add (i.const_mul _)) fun y => ?_).trans ?_
  · have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (z * y)) (sub_nonneg.2 θ) (div_nonneg u0 a0.le) (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at this
    rwa [← mul_assoc, div_mul_cancel₀ _ a0.ne'] at this
  · rw [integral_add (integrable_const _) (i.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul]
    nlinarith [mul_le_mul_of_nonneg_left s (div_nonneg u0 a0.le), mul_nonneg (sub_nonneg.2 θ) (sub_nonneg.2 o)]
/-- The value on the real line from the values of three parts of the shells. -/
theorem Tabled.parts {μ : Measure ℝ} {x y z : List ℕ} (h : Tabled μ (add₃ x y z)) (hx : x.length = 270) (hy : y.length = 270) (hz : z.length = 270) {a u v w : ℕ} (ha : a ≤ 1340)
    (hu : value (scaled x) a ≤ u) (hv : value (scaled y) a ≤ v) (hw : value (scaled z) a ≤ w) : ∫ y, exp (a / 243 * y) ∂μ ≤ (mkRat (u + v + w + 15 : ℕ) (3 ^ 16) : ℚ) := by
  have re {l : List ℕ} (hl : l.length = 270) : ((horner a 0 (scaled l) 0 0 0 0).1 : ℝ) = ∑ k ∈ range 270, (l.getD k 0 * 2187 ^ (269 - k) : ℕ) * (a : ℝ) ^ k := by
    have := horner_sum hl a 0
    rw [parts4, horner_real] at this
    exact_mod_cast (by simpa using this : (((horner a 0 (scaled l) 0 0 0 0).1 : ℝ) : ℂ) = ((∑ k ∈ range 270, (l.getD k 0 * 2187 ^ (269 - k) : ℕ) * (a : ℝ) ^ k : ℝ) : ℂ))
  have e : ((horner a 0 (scaled (add₃ x y z)) 0 0 0 0).1 : ℝ) = (horner a 0 (scaled x) 0 0 0 0).1 + ((horner a 0 (scaled y) 0 0 0 0).1 + (horner a 0 (scaled z) 0 0 0 0).1) := by
    rw [re h.length, re hx, re hy, re hz, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k hk => by rw [(add₃_getD hx hy hz).2 k (mem_range.1 hk)]; push_cast; ring
  have n := (abs_le.1 (real_near h ha)).2
  have p := (value_mem (scaled x) a).2; have q := (value_mem (scaled y) a).2; have r := (value_mem (scaled z) a).2
  have hu := (Nat.cast_le (α := ℝ)).2 hu; have hv := (Nat.cast_le (α := ℝ)).2 hv; have hw := (Nat.cast_le (α := ℝ)).2 hw
  rw [e, add_div _ _ ((3 : ℝ) ^ 1887), add_div _ _ ((3 : ℝ) ^ 1887)] at n
  rw [Rat.mkRat_eq_div]
  generalize ((horner a 0 (scaled x) 0 0 0 0).1 / 3 ^ 1887 : ℝ) = X, ((horner a 0 (scaled y) 0 0 0 0).1 / 3 ^ 1887 : ℝ) = Y, ((horner a 0 (scaled z) 0 0 0 0).1 / 3 ^ 1887 : ℝ) = Z at *
  push_cast; linarith

/-! ## The terms below zero -/
theorem le_lowUp (ht : 2 < t) : lowTransform L t ≤ lowUp L t := by
  have t2 : (2 : ℝ) < t := by exact_mod_cast ht
  have x : (1 - t) * lnLo ≤ -1 / 2 := by rw [lnLo]; linarith
  have r1 : (expUp ((1 - t) * lnLo) : ℝ) < 1 := by exact_mod_cast expUp_lt_one x
  have r : (2 : ℝ) ^ (1 - t : ℝ) ≤ expUp ((1 - t) * lnLo) := by
    rw [rpow_def_of_pos two_pos]
    exact exp_le_expUp (by push_cast; nlinarith [log_two_mem.1]) (by linarith)
  have s : toothMgf L t ≤ (((teeth L).map fun n : ℕ => exUp (t * (n * lnHi / (3 * 2 ^ 37)))).sum / (teeth L).length : ℚ) := by
    rw [toothMgf, mean_tooth, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le, ENNReal.toReal_div, ENNReal.toReal_ofReal (sum_nonneg fun _ _ => (exp_pos _).le),
      ENNReal.toReal_natCast, sum_getD rfl, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
    refine div_le_div_of_nonneg_right (sum_le_sum fun J _ => le_exUp ?_) (Nat.cast_nonneg _)
    rw [unit, ← mul_div_assoc]; push_cast; gcongr; exact log_two_mem.2
  rw [lowUp, forceQ_eq, lowTransform]
  refine le_ru' ?_
  have p : (0 : ℝ) < 2 ^ (1 - t : ℝ) := by positivity
  have s0 : 0 ≤ toothMgf L t := ENNReal.toReal_nonneg
  rw [Rat.cast_mul]
  generalize expUp ((1 - t) * lnLo) = u at *
  generalize (((teeth L).map fun n : ℕ => exUp (t * (n * lnHi / (3 * 2 ^ 37)))).sum / (teeth L).length : ℚ) = v at *
  push_cast
  have : 0 < 1 - (u : ℝ) := by linarith
  have : 0 < 1 - (2 : ℝ) ^ (1 - t : ℝ) := by linarith
  have := s0.trans s
  have := p.le.trans r
  gcongr

/-! ## The integral on the vertical line -/
theorem line_le (hL : L ∈ lines) {T : List ℕ} (hT : Tabled (shape H) T) (hH : Majors b b' τ c H) (ha : a ≤ p) (b0 : 0 < b) {k : ℕ} (ht : (k : ℚ) / 243 / b = t) (k1 : k ≤ 1200) {h : ℕ} (h1 : 1 ≤ h)
    (n : ℕ) {η m : ℚ} (η0 : 0 < η) (hη : η ≤ Check.lenOf L lnLo ^ 2 / (b ^ 2 * ((1 + t * Check.tOf L lnHi) * ((1 + t * Check.tOf L lnHi) ^ 2 + (12 / b * Check.tOf L lnHi) ^ 2))))
    (hm : mgf (cover a b c H) t ≤ m) : onLine L h n (cover a b c H) t ≤ (∫ x in Set.Ioi (0 : ℝ), exp (-((h * η : ℚ) * x ^ 2) / 2) *
      (factorUp p b c t * ‖transformOf (shape H) (k / 243 + x * Complex.I)‖ + rareUp (p - c) b t) ^ n) / b + exUp (-72 * (h * η)) * m ^ n * 20536 := by
  have b0' : (0 : ℝ) < b := Rat.cast_pos.2 b0
  have η0 : (0 : ℝ) < η := Rat.cast_pos.2 η0
  have h1' : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have e : (t : ℝ) * b = k / 243 := by rw [← ht]; push_cast; exact div_mul_cancel₀ _ b0'.ne'
  have t0 : 0 ≤ t := by rw [← ht]; positivity
  have t0' : (0 : ℝ) ≤ t := by exact_mod_cast t0
  have tb : t * b ≤ 17 := by
    have : (k : ℚ) ≤ 1200 := by exact_mod_cast k1
    rw [← ht, div_mul_cancel₀ _ b0.ne']; linarith
  have cv := cover_transform hH ha t0 b0.le tb
  have α0 : (0 : ℝ) ≤ factorUp p b c t := Rat.cast_nonneg.2 (cv 0).2.1
  have e0 : (0 : ℝ) ≤ rareUp (p - c) b t := Rat.cast_nonneg.2 (cv 0).2.2
  replace cv w := (cv w).1
  generalize (factorUp p b c t : ℝ) = α at *
  generalize (rareUp (p - c) b t : ℝ) = r at *
  have hη := (Rat.cast_le (K := ℝ)).2 hη
  have x := le_exUp (x := -72 * (h * η)) (q := -72 * (h * η)) (by push_cast; rfl)
  generalize exUp _ = X at *
  push_cast at hη ⊢
  have m0 := (mgf_nonneg ..).trans hm
  have s2 : 2⁻¹ ^ 28 ≤ h * Prem.s2 := by have := Prem.Grid.r2_le; have := Prem.Grid.r2_pos; rw [Prem.r2] at *; nlinarith
  have s := integral_comp_mul_left_Ioi (fun x : ℝ => exp (-(h * η * x ^ 2) / 2) * (α * ‖transformOf (shape H) (k / 243 + x * Complex.I)‖ + r) ^ n) 0 b0'
  rw [mul_zero, smul_eq_mul, ← div_eq_inv_mul] at s
  have z : (k / 243 : ℂ) = (k / 243 : ℝ) := by push_cast; rfl
  have i1 : IntegrableOn (fun w : ℝ => exp (-(h * η * (b * w) ^ 2) / 2) * (α * ‖transformOf (shape H) (k / 243 + (b * w : ℝ) * Complex.I)‖ + r) ^ n) (Set.Ioi 0) := by
    have : Continuous fun w : ℝ => transformOf (shape H) ((k / 243 : ℝ) + (b * w : ℝ) * Complex.I) := (transform_continuous hT (k / 243)).comp (continuous_const_mul (b : ℝ))
    rw [z]
    refine Integrable.integrableOn (((integrable_exp_neg_mul_sq (b := h * η * b ^ 2 / 2) (by positivity)).mul_const
      ((α * ∫ y, exp (k / 243 * y) ∂shape H + r) ^ n)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun w => ?_))
    have := transform_le hT (k / 243) (b * w)
    rw [Real.norm_of_nonneg (by positivity), show -((h : ℝ) * η * (b * w) ^ 2) / 2 = -(h * η * b ^ 2 / 2) * w ^ 2 by ring]
    gcongr
  have i2 : IntegrableOn (fun w : ℝ => X * m ^ n * exp (-(2⁻¹ ^ 29) * w ^ 2)) (Set.Ioi 0) := ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).integrableOn
  rw [← s, onLine]
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity) (i1.add i2) (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_)).trans ?_
  · have w0 : 0 < w := hw
    obtain ⟨u0, u1⟩ := Check.t_mem L
    have u2 := Check.t_nonneg L
    have l0 := Check.lenOf_nonneg hL
    have B1 := pow_le_pow_left₀ l0 (Check.B_mem hL).1 2
    generalize (Check.tOf L lnHi : ℝ) = u at *
    have u3 := u2.trans u1
    have fall (v : ℝ) (v0 : 0 ≤ v) (v1 : v ≤ w) (v2 : v ≤ 12 / b) :
        exp (-(L.B ^ 2 * w ^ 2 / (2 * ((1 + t * L.t) * ((1 + t * L.t) ^ 2 + (w * L.t) ^ 2))))) ^ h ≤ exp (-(h * η * (b * v) ^ 2) / 2) := by
      rw [← exp_nat_mul, exp_le_exp, mul_neg, neg_div, neg_le_neg_iff, mul_assoc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have a1 : η * (b * v) ^ 2 ≤ L.B ^ 2 * v ^ 2 / ((1 + t * L.t) * ((1 + t * L.t) ^ 2 + (v * L.t) ^ 2)) := by
        refine (mul_le_mul_of_nonneg_right hη (sq_nonneg _)).trans ?_
        rw [mul_pow (b : ℝ) v, div_mul_eq_mul_div, mul_left_comm (_ ^ 2) ((b : ℝ) ^ 2), mul_div_mul_left _ _ (by positivity)]
        gcongr
      have a2 : v ^ 2 / ((1 + t * L.t) ^ 2 + (v * L.t) ^ 2) ≤ w ^ 2 / ((1 + t * L.t) ^ 2 + (w * L.t) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v0 v1 2) (sq_nonneg (1 + t * L.t))]
      rw [mul_comm (2 : ℝ), ← div_div]
      refine div_le_div_of_nonneg_right (a1.trans ?_) zero_le_two
      rw [← div_mul_div_comm, ← div_mul_div_comm]
      gcongr
    have g : exp (-(√(h * Prem.s2) * w) ^ 2 / 2) ≤ exp (-(2⁻¹ ^ 29) * w ^ 2) := by
      rw [exp_le_exp, mul_pow, sq_sqrt (le_trans (by positivity) s2)]
      nlinarith [mul_le_mul_of_nonneg_right s2 (sq_nonneg w)]
    rcases le_total w (12 / b) with far | far
    · have y : (((t : ℝ) + w * Complex.I) * (b : ℝ) : ℂ) = k / 243 + (b * w : ℝ) * Complex.I := by
        have := congrArg Complex.ofReal e
        push_cast at this ⊢
        linear_combination this
      refine le_add_of_le_of_nonneg ((mul_le_of_le_one_left (by positivity) (g.trans (exp_le_one_iff.2 (by nlinarith [sq_nonneg w])))).trans ?_) (by have := (exp_pos _).le.trans x; positivity)
      exact mul_le_mul (fall w w0.le le_rfl far) (pow_le_pow_left₀ (norm_nonneg _) (y ▸ cv w) n) (by positivity) (exp_pos _).le
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [mul_comm]
      refine mul_le_mul (mul_le_mul ((fall (12 / b) (by positivity) far le_rfl).trans (le_trans (le_of_eq (congrArg _ (by field_simp; ring))) x))
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_transform ..).trans hm) n) (by positivity) ((exp_pos _).le.trans x)) g (exp_pos _).le (by have := (exp_pos _).le.trans x; positivity)
  · rw [integral_add' i1 i2, integral_const_mul, integral_gaussian_Ioi]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by have := (exp_pos _).le.trans x; positivity))
    rw [div_le_iff₀ two_pos]
    exact sqrt_le_iff.2 ⟨by norm_num, by rw [div_le_iff₀ (by positivity)]; linarith [pi_lt_d6]⟩

/-! ## One row -/
theorem tilt {x M : ℝ} {q m : ℚ} (n : ℕ) (h : x ≤ q) (M0 : 0 ≤ M) (hM : M ≤ m) : exp x * M ^ n ≤ exUp q * m ^ n :=
  mul_le_mul (le_exUp h) (pow_le_pow_left₀ M0 hM n) (pow_nonneg M0 n) ((exp_pos _).le.trans (le_exUp h))
theorem offset_le (hL : L ∈ lines) (b : ℚ) : L.C * unit + margin L b ≤ ru (L.follow.C * (lnHi / (3 * 2 ^ 37)) + marginUp L b) ∧
    -(L.C * unit) + margin L b ≤ ru (-(L.follow.C * (lnLo / (3 * 2 ^ 37))) + marginUp L b) := by
  have C0 : (0 : ℝ) ≤ L.follow.C := by exact_mod_cast (by decide +kernel : ∀ L ∈ lines, 0 ≤ L.follow.C) L hL
  have u1 : (lnLo / (3 * 2 ^ 37) : ℝ) ≤ unit := div_le_div_of_nonneg_right log_two_mem.1 (by norm_num)
  have u2 : unit ≤ (lnHi / (3 * 2 ^ 37) : ℝ) := div_le_div_of_nonneg_right log_two_mem.2 (by norm_num)
  have mg : margin L b ≤ marginUp L b := by
    have : (0 : ℝ) ≤ L.slack := by rw [Line.slack]; positivity
    rw [margin, marginUp]; push_cast; gcongr
  constructor <;> refine le_ru' ?_ <;> rw [Check.C_eq hL, Rat.cast_add] <;> push_cast <;> gcongr
theorem point_mem (b0 : 0 < b) (k : ℕ) (hk : k ≤ 1200) : 0 ≤ (k : ℚ) / 243 / b ∧ (k : ℚ) / 243 / b * b ≤ 17 ∧ (((k : ℚ) / 243 / b : ℚ) : ℝ) * b = k / 243 := by
  have : (k : ℚ) ≤ 1200 := by exact_mod_cast hk
  exact ⟨by positivity, by rw [div_mul_cancel₀ _ b0.ne']; linarith, by push_cast; exact div_mul_cancel₀ _ (Rat.cast_pos.2 b0).ne'⟩
theorem low_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ lowTransform L t := by have := sub_pos.2 (two_rpow_lt_one ht); exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
theorem join₃ {x y z : ℝ} {p q r : ℚ} (c : (1 + 2⁻¹ ^ 150) * (p + q + r) ≤ 0.305 / 2 ^ 72) (hx : x ≤ p) (hy : y ≤ q) (hz : z ≤ r) : (1 + 2⁻¹ ^ 150) * (x + y + z) ≤ 0.305 / 2 ^ 72 :=
  (mul_le_mul_of_nonneg_left (add_le_add_three hx hy hz) (by positivity)).trans (cast_le' c (by push_cast; rfl) (by push_cast; rfl))
theorem join₂ {x y : ℝ} {p q : ℚ} (c : 1.001 * (p + q) ≤ 2⁻¹ ^ 191) (hx : x ≤ p) (hy : y ≤ q) : 1.001 * (x + y) ≤ 2⁻¹ ^ 191 :=
  (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity)).trans (cast_le' c (by push_cast; rfl) (by push_cast; rfl))
theorem Passed.computed {n : ℕ} {X : Choice} {t₀ t₁ t₂ sizes : List ℕ} {v v' : Fin 3 → ℕ} (P : Passed n X t₀ t₁ t₂ sizes v v') (hL : L ∈ lines) (hn : L.number = n) : Computed L := by
  obtain ⟨⟨va, vb⟩, ⟨rfl, rfl, rfl, l₀, l₁, l₂⟩, ⟨p₀, p₁, p₂⟩, rfl, row⟩ := P
  have c := row L hL hn
  clear row
  simp only [rowWith, Side.part, forceL_eq, forceQ_eq, forceN_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, -Nat.reducePow] at c p₀ p₁ p₂
  obtain ⟨⟨d1, d2, b1, b2, b3, τ1, τ2, γ1, γ2, a1, a2, hE, t2, t100, l100, s1, s100, s100', o1, o2, x1, x2, x3, η0, η1⟩, c⟩ := c
  have b0 : 0 < X.up.b := by
    have : (0 : ℝ) < X.up.b := by
      have := (Rat.cast_le (K := ℝ)).2 b1
      push_cast at this
      linarith [(facts hL).B.1, (Check.B_mem hL).2]
    exact_mod_cast this
  have TU := tabled va b0 l₀ l₁ l₂
  have TD := tabled vb (d1 ▸ b0) p₀.1 p₁.1 p₂.1
  have MU := majors va b0
  have MD := majors vb (d1 ▸ b0)
  rw [d1, d2] at MD
  have V₁ := TD.parts p₀.1 p₁.1 p₂.1 (by omega) p₀.2.1 p₁.2.1 p₂.2.1
  have V₃ := TD.parts p₀.1 p₁.1 p₂.1 (by omega) p₀.2.2 p₁.2.2 p₂.2.2
  generalize add₃ (X.up.coefs 0 21) (X.up.coefs 21 21) (X.up.coefs 42 21) = T at *
  generalize mkRat (v 0 + v 1 + v 2 + 15 : ℕ) (3 ^ 16) = w₁ at *
  generalize mkRat (v' 0 + v' 1 + v' 2 + 15 : ℕ) (3 ^ 16) = w₃ at *
  generalize X.up.b = b at *
  have b0' : (0 : ℝ) < b := Rat.cast_pos.2 b0
  obtain ⟨pu, pd⟩ := offset_le hL b
  generalize ru (L.follow.C * (lnHi / (3 * 2 ^ 37)) + marginUp L b) = p at *
  generalize ru (-(L.follow.C * (lnLo / (3 * 2 ^ 37))) + marginUp L b) = p' at *
  have at' := point_mem b0
  obtain ⟨y1, y2, y3⟩ := at' X.a (by omega)
  have mt := le_coverUp MU pu y1 b0.le y2 (y3 ▸ realUp_spec TU (a := X.a) (by omega))
  obtain ⟨z1, z2, z3⟩ := at' X.a₂ x2
  have ms := le_coverUp MU pu z1 b0.le z2 (z3 ▸ realUp_spec TU (a := X.a₂) (by omega))
  obtain ⟨j1, j2, j3⟩ := at' X.a₁ x1
  have ml := le_coverUp MD pd j1 b0.le j2 (j3 ▸ V₁)
  obtain ⟨q1, q2, q3⟩ := at' X.a₃ x3
  have ms' := le_coverUp MD pd q1 b0.le q2 (q3 ▸ V₃)
  have m1 := le_coverUp (t := 1) MU pu zero_le_one b0.le (by linarith) (v := realUp (scaled T) ⌈243 * b⌉.toNat) (by
    have p : 0 < ⌈243 * b⌉ := Int.ceil_pos.2 (by linarith)
    have e : 243 * b ≤ (⌈243 * b⌉.toNat : ℚ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg p.le]; exact Int.le_ceil _
    have e := (Rat.cast_le (K := ℝ)).2 e
    exact TU.chord ⟨by omega, by omega⟩ (by push_cast; linarith) (by push_cast at e ⊢; linarith) o2)
  obtain ⟨-, α0, e0⟩ := cover_transform MU pu y1 b0.le y2 0
  have line := fun (h n : ℕ) (h1 : 1 ≤ h) => line_le hL TU MU pu b0 rfl (by omega) h1 n η0 (η1.trans (sub_le_self _ (by norm_num))) mt
  generalize (X.a : ℚ) / 243 / b = t at *
  generalize (X.a₁ : ℚ) / 243 / b = lam at *
  generalize (X.a₂ : ℚ) / 243 / b = s at *
  generalize (X.a₃ : ℚ) / 243 / b = s' at *
  have up {p q : ℚ} (h : p ≤ q) : (p : ℝ) ≤ q := Rat.cast_le.2 h
  have t2' : (2 : ℝ) < t := by exact_mod_cast t2
  rw [Rat.cast_one] at m1
  refine ⟨b, X.up.b', X.up.τ, X.up.c, _, X.down.τ, X.down.c, _, t, lam, s, s', ⟨le_trans ?_ (up b1), by simpa using up b2, (up b3).trans ?_⟩, MU, MD, (up τ1).trans (Check.t_mem L).1,
    (up τ2).trans (by simpa using (Check.t_mem L).2), by simpa using up γ1, by simpa using up γ2, by linarith, by simpa using up t100, by simpa using up j1, by simpa using up l100, by simpa using up z1, by simpa using up s100,
    by simpa using up q1, by simpa using up s100', fun h h1 h2 => ?_⟩
  · push_cast; exact mul_le_mul_of_nonneg_left (Check.B_mem hL).2 (by norm_num)
  · have : (0 : ℝ) ≤ L.follow.b - 2 := by have := (facts hL).b.1; rw [Check.b_eq hL] at this; exact_mod_cast (by omega : 0 ≤ L.follow.b - 2)
    rw [Check.b_eq hL, Line.scale, div_div_eq_mul_div, mul_div_assoc (_ - 2 : ℝ)]; push_cast
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left log_two_mem.1 (Nat.cast_nonneg _)) ?_) this) ?_ <;> norm_num
  obtain ⟨c1, c2⟩ := c h (List.mem_range'_1.2 ⟨h1, by omega⟩)
  clear c
  replace h1 := (facts hL).size.1.trans h1
  generalize mkRat _ (3 ^ 20) = η at *
  have η2 : 0 < h * η := mul_pos (Nat.cast_pos.2 h1) η0
  have cells := cells_spec TU (n := L.T' - h) (m := coverUp p b X.up.c t (realUp (scaled T) X.a)) ⟨a1, a2⟩ hE α0 e0 η2 (le_ru _)
  constructor
  · refine join₃ c1 ?_ ?_ ?_
    · rw [lowPart, Rat.cast_mul, Rat.cast_div, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_div _ b, Rat.cast_ofScientific]
      refine low_shape (exp_pos _).le (le_exUp ?_) ?_ (le_lowUp t2) (onLine_nonneg ..) ((line h _ h1).trans (add_le_add (div_le_div_of_nonneg_right cells b0'.le) (by push_cast; rfl))) (by linarith)
      · have := spread_le hL h (s := t) (by linarith) t100 (.inr (by linarith))
        push_cast; linarith
      · exact low_nonneg (by linarith)
    · simp only [cutPart, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_ofScientific]
      rw [mul_assoc, mul_assoc _ _ (_ ^ (L.T' - h))]
      exact mul_le_mul_of_nonneg_left (tilt _ (by push_cast; rfl) (mgf_nonneg ..) m1) (mul_nonneg (by norm_num) h.cast_nonneg)
    · simp only [highPart, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
      rw [mul_assoc, mul_assoc _ _ (_ ^ (L.T' - h))]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left log_two_mem.1 L.chain.cast_nonneg) (show (0 : ℝ) ≤ lam by simpa using up j1)
      have := spread_le hL h (s := -lam) (by linarith) (by linarith) (.inl (by linarith))
      exact mul_le_mul_of_nonneg_left (tilt _ (by push_cast at *; linarith) (mgf_nonneg ..) ml) (by positivity)
  · refine join₂ c2 ?_ ?_ <;> rw [Rat.cast_mul, Rat.cast_pow]
    · have := spread_le hL h (s := s) (by linarith) (by linarith) (.inr s1)
      exact tilt _ (by push_cast; linarith) (mgf_nonneg ..) ms
    · have := spread_le hL h (s := -s') (by linarith) (by linarith) (.inl (by linarith))
      exact tilt _ (by push_cast at *; linarith) (mgf_nonneg ..) ms'

end Glaze.Game.Joined.Qty
