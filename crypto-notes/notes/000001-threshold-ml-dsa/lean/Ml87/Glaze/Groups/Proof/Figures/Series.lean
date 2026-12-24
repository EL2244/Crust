import Ml87.Glaze.Groups.Proof.Figures.Moments
-- A copy of `Ml87.Glaze.Joined.Proof.Figures.Series` for keys on small groups.
/-! # The transform of a cheater's score as a power series, and its integral cell by cell -/
noncomputable section
namespace Glaze.Game.Joined.Qty
open MeasureTheory ProbabilityTheory Real Finset Glaze.Proof.Table Pingo.Scores.Proof Glaze.Game.Qty
open scoped Nat

def transformOf (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ y, Complex.exp (z * y) ∂μ
/-- A bounded distribution with a table of its coefficients. -/
structure Tabled (μ : Measure ℝ) (T : List ℕ) : Prop where
  prob : IsProbabilityMeasure μ
  bound : ∀ᵐ y ∂μ, |y| ≤ 27.1
  tail : ∫ y, exp (10.4 * |y|) ∂μ ≤ 2 * 2.72 ^ 154
  length : T.length = 270
  near : ∀ k < 270, |(∫ y, y ^ k ∂μ) / k ! * 9 ^ k * 3 ^ 20 - T.getD k 0| ≤ 3
variable {μ : Measure ℝ} {T : List ℕ}
theorem integrable_of_bound [IsFiniteMeasure μ] (h : ∀ᵐ y ∂μ, |y| ≤ 27.1) {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-27.1 : ℝ)) (b := 27.1)).exists_bound_of_continuousOn hf.continuousOn
  exact .of_bound hf.aestronglyMeasurable M (h.mono fun y hy => hM _ (abs_le.1 hy))
theorem Tabled.integrable (h : Tabled μ T) {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) : Integrable f μ := have := h.prob; integrable_of_bound h.bound hf

variable {b b' τ c : ℝ} {H : ℕ → ℝ → ℝ}
theorem Majors.ae (hH : Majors b b' τ c H) : ∀ᵐ p ∂(projLaw 256 1).prod (Glaze.unif (ZMod 32 × ZMod 32)), |p.1| ≤ 1 ∧ |H (shell p.2.1 p.2.2) p.1| ≤ 23.6 * |p.1| + 3.5 := by
  have := unif_prob (ZMod 32 × ZMod 32)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (projLaw_ae_bound 256 1 zero_le_one)] with p hp
  exact ⟨hp, hH.size _ (shell_lt ..) _ (abs_le.1 hp)⟩
theorem Majors.bound (hH : Majors b b' τ c H) : ∀ᵐ y ∂shape H, |y| ≤ 27.1 := by
  rw [shape, ae_map_iff hH.measurable.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
  exact hH.ae.mono fun p hp => by linarith [hp.1, hp.2]
theorem Majors.tail (hH : Majors b b' τ c H) : ∫ y, exp (10.4 * |y|) ∂shape H ≤ 2 * 2.72 ^ 154 := by
  have := unif_prob (ZMod 32 × ZMod 32)
  have := projLaw_prob 256 1
  have i (r : ℝ) : Integrable (fun u => exp (r * u)) (projLaw 256 1) := integrable_comp_bdd (f := fun u => exp (r * u)) (by fun_prop) measurable_id (projLaw_ae_bound 256 1 zero_le_one)
  rw [shape, integral_map hH.measurable.aemeasurable (by fun_prop)]
  refine (integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le) (g := fun p => exp 36.4 * (exp (245.44 * p.1) + exp (-245.44 * p.1)))
    ((((i _).add (i _)).comp_fst _).const_mul _) (hH.ae.mono fun p hp => ?_)).trans ?_
  · refine (exp_le_exp.2 (show _ ≤ 36.4 + 245.44 * |p.1| by linarith [hp.2])).trans ?_
    rw [exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rcases abs_choice p.1 with e | e <;> rw [e]
    exacts [le_add_of_nonneg_right (exp_pos _).le, by rw [mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le]
  · rw [integral_const_mul, integral_fun_fst (fun u => exp (245.44 * u) + exp (-245.44 * u)), probReal_univ, one_smul, integral_add (i _) (i _)]
    refine (mul_le_mul_of_nonneg_left (add_le_add (projLaw_mgf _) (projLaw_mgf _)) (exp_pos _).le).trans ?_
    rw [neg_sq, ← two_mul, mul_left_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left ((exp_le_exp.2 (by norm_num)).trans (Prem.exp_nat_le 154)) zero_le_two
theorem shape_moment {S : Side} (hH : Majors b b' τ c S.H) (k : ℕ) : ∫ y, y ^ k ∂shape S.H = Game.Qty.dens / 1024 * ∑ s ∈ range 63, S.moment k s := by
  have := unif_prob (ZMod 32 × ZMod 32)
  have := projLaw_prob 256 1
  have one (s : ℕ) : ∫ u, S.H s u ^ k ∂projLaw 256 1 = Game.Qty.dens * ∫ u in (-1 : ℝ)..1, S.H s u ^ k * (1 - u ^ 2) ^ 127 := by
    have := setIntegral_projLaw (fun u => S.H s u ^ k) MeasurableSet.univ
    rw [Measure.restrict_univ, Set.univ_inter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)] at this
    rw [this, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [shape, integral_map hH.measurable.aemeasurable (by fun_prop), integral_prod_symm _ (integrable_comp_bdd (f := fun y => y ^ k) (by fun_prop) hH.measurable
    (hH.ae.mono fun p hp => show _ ≤ (27.1 : ℝ) by linarith [hp.1, hp.2]))]
  simp only [one]
  rw [Glaze.unif, integral_smul_measure, integral_count, Prem.sum_shell fun s => Game.Qty.dens * ∫ u in (-1 : ℝ)..1, S.H s u ^ k * (1 - u ^ 2) ^ 127, mul_sum, smul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [Side.moment, Fintype.card_prod, ZMod.card, smul_eq_mul, nsmul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast; ring
theorem add₃_getD {x y z : List ℕ} (hx : x.length = 270) (hy : y.length = 270) (hz : z.length = 270) :
    (add₃ x y z).length = 270 ∧ ∀ k < 270, (add₃ x y z).getD k 0 = x.getD k 0 + (y.getD k 0 + z.getD k 0) := by
  refine ⟨by simp [add₃, hx, hy, hz], fun k hk => ?_⟩
  simp only [add₃, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem (hx ▸ hk), List.getElem?_eq_getElem (hy ▸ hk), List.getElem?_eq_getElem (hz ▸ hk)]
  rfl
theorem tabled {S : Side} (h : S.valid = true) (b0 : 0 < S.b) (l₀ : (S.coefs 0 21).length = 270) (l₁ : (S.coefs 21 21).length = 270) (l₂ : (S.coefs 42 21).length = 270) :
    Tabled (shape S.H) (add₃ (S.coefs 0 21) (S.coefs 21 21) (S.coefs 42 21)) := by
  have m := majors h b0
  refine ⟨m.prob, m.bound, m.tail, (add₃_getD l₀ l₁ l₂).1, fun k hk => ?_⟩
  have a := abs_le.1 (coefs_near h (s := 0) (n := 21) (by norm_num) (l₀ ▸ hk))
  have b := abs_le.1 (coefs_near h (s := 21) (n := 21) (by norm_num) (l₁ ▸ hk))
  have c := abs_le.1 (coefs_near h (s := 42) (n := 21) (by norm_num) (l₂ ▸ hk))
  rw [(add₃_getD l₀ l₁ l₂).2 k hk, shape_moment m, show range 63 = range (21 + 21 + 21) from rfl, sum_range_add, sum_range_add, abs_le]
  simp only [zero_add, mul_add, add_div, add_mul, Nat.cast_add, show 21 + 21 = 42 from rfl] at *
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-! ## The series -/
theorem exp_tail {r θ : ℝ} (h : 0 ≤ r) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (n : ℕ) : exp r - ∑ m ∈ range n, r ^ m / m ! ≤ θ ^ n * exp (r / θ) := by
  have s (x : ℝ) : HasSum (fun m => x ^ m / m !) (exp x) := by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  refine (hasSum_le (fun m => ?_) ((hasSum_nat_add_iff' n).2 (s r)) (((hasSum_nat_add_iff' n).2 (s (r / θ))).mul_left (θ ^ n))).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (sum_nonneg fun _ _ => by positivity)) (by positivity))
  rw [← mul_div_assoc, show r ^ (m + n) = θ ^ m * (θ ^ n * (r / θ) ^ (m + n)) by rw [← mul_assoc, ← pow_add, ← mul_pow, mul_div_cancel₀ _ θ0.ne']]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (pow_le_one₀ θ0.le θ1)) (by positivity)
theorem horner_sum (hT : T.length = 270) (a b : ℕ) : parts4 (horner a b (scaled T) 0 0 0 0) = ∑ k ∈ range 270, (T.getD k 0 * 2187 ^ (269 - k) : ℕ) * (a + b * Complex.I) ^ k := by
  have e : scaled T = (List.range 270).reverse.map fun k => T.getD k 0 * 2187 ^ (269 - k) := List.ext_getElem (by simp [scaled, hT]) fun i h1 h2 => by
    have hi : i < 270 := by simpa using h2
    simp only [scaled, List.getElem_mapIdx, List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_range, hT, show 270 - 1 = 269 from rfl]
    rw [List.getD_eq_getElem _ _ (by omega), Nat.sub_sub_self (by omega)]
  rw [horner_eq, e, foldl_range, show parts4 (0, 0, 0, 0) = 0 by simp [parts4], zero_mul, zero_add]
variable (h : Tabled μ T)
include h
theorem value_near {a b : ℕ} (hab : a ^ 2 + b ^ 2 ≤ 1340 ^ 2) : ‖transformOf μ ((a + b * Complex.I) / 243) - parts4 (horner a b (scaled T) 0 0 0 0) / 3 ^ 1903‖ ≤ 12 / 3 ^ 16 := by
  set s : ℂ := (a + b * Complex.I) / 243 with hs
  have n : ‖s‖ ≤ 5.515 := by
    rw [hs, norm_div, div_le_iff₀ (by simp), show (a + b * Complex.I : ℂ) = (a : ℝ) + (b : ℝ) * Complex.I by simp, Complex.norm_add_mul_I]
    have : (a : ℝ) ^ 2 + b ^ 2 ≤ 1340 ^ 2 := by exact_mod_cast hab
    exact sqrt_le_iff.2 ⟨by positivity, this.trans (by norm_num)⟩
  have e : parts4 (horner a b (scaled T) 0 0 0 0) / 3 ^ 1903 = ∑ k ∈ range 270, s ^ k * (T.getD k 0 / (9 ^ k * 3 ^ 20) : ℝ) := by
    rw [horner_sum h.length, sum_div]
    refine sum_congr rfl fun k hk => ?_
    have p : (3 : ℂ) ^ 1903 = 3 ^ 20 * (2187 ^ (269 - k) * (243 ^ k * 9 ^ k)) := by
      rw [← mul_pow, show (243 : ℂ) * 9 = 2187 by norm_num, ← pow_add, Nat.sub_add_cancel (by have := mem_range.1 hk; omega), show (2187 : ℂ) = 3 ^ 7 by norm_num, ← pow_mul, ← pow_add]
    rw [p, hs, div_pow]; push_cast; field_simp
  have t : ‖transformOf μ s - ∑ k ∈ range 270, s ^ k * ((∫ y, y ^ k ∂μ) / k ! : ℝ)‖ ≤ 2 / 3 ^ 16 * 2 := by
    have e : ∑ k ∈ range 270, s ^ k * ((∫ y, y ^ k ∂μ) / k ! : ℝ) = ∫ y : ℝ, ∑ k ∈ range 270, (s * y) ^ k / k.factorial ∂μ := by
      rw [integral_finsetSum _ fun k _ => h.integrable (by fun_prop)]
      refine sum_congr rfl fun k _ => ?_
      rw [← integral_div, ← integral_complex_ofReal, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => by simp [mul_pow, mul_div_assoc])
    rw [e, transformOf, ← integral_sub (h.integrable (by fun_prop)) (h.integrable (by fun_prop))]
    refine (norm_integral_le_of_norm_le (g := fun y => (5.515 / 10.4) ^ 270 * exp (10.4 * |y|)) (h.integrable (by fun_prop)) (.of_forall fun y => ?_)).trans ?_
    · refine (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum _ _).trans ((exp_tail (θ := 5.515 / 10.4) (norm_nonneg _) (by norm_num) (by norm_num) _).trans ?_)
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by norm_num)]
      nlinarith [abs_nonneg y]
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left h.tail (by positivity)).trans ?_
      exact cast_le' (by decide +kernel : (5.515 / 10.4 : ℚ) ^ 270 * (2 * 2.72 ^ 154) ≤ 2 / 3 ^ 16 * 2)
        (by simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofScientific, Rat.cast_ofNat]) (by simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat])
  have d : ‖∑ k ∈ range 270, s ^ k * ((∫ y, y ^ k ∂μ) / k ! : ℝ) - ∑ k ∈ range 270, s ^ k * (T.getD k 0 / (9 ^ k * 3 ^ 20) : ℝ)‖ ≤ 270 * (3 / 3 ^ 20) * (4 / 5) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le_of_le (n := fun k => (2 / 3) ^ k * (3 / 3 ^ 20)) _ fun k hk => ?_).trans ?_
    · rw [← mul_sub, norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show (∫ y, y ^ k ∂μ) / k.factorial - T.getD k 0 / (9 ^ k * 3 ^ 20) = ((∫ y, y ^ k ∂μ) / k ! * 9 ^ k * 3 ^ 20 - T.getD k 0) / (9 ^ k * 3 ^ 20) by field_simp, abs_div,
        abs_of_pos (a := (9 : ℝ) ^ k * 3 ^ 20) (by positivity)]
      calc _ ≤ (6 : ℝ) ^ k * (3 / (9 ^ k * 3 ^ 20)) := by gcongr; exacts [n.trans (by norm_num), h.near k (mem_range.1 hk)]
        _ = _ := by rw [show (2 / 3 : ℝ) = 6 / 9 by norm_num, div_pow]; field_simp
    · rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_of_lt_one (by norm_num) (by norm_num))) (by positivity)).trans (by norm_num)
  rw [e]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add t d).trans (by norm_num))
omit h in
theorem abs_le_div (x x' : ℕ) : |(x - x' : ℝ)| / 3 ^ 1887 ≤ ((x - x' + (x' - x)) / 3 ^ 1887 + 1 : ℕ) := by
  have e : |(x - x' : ℝ)| = ((x - x' + (x' - x) : ℕ) : ℝ) := by
    rcases le_total x x' with c | c
    · rw [Nat.sub_eq_zero_of_le c, zero_add, Nat.cast_sub c, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 c))]
    · rw [Nat.sub_eq_zero_of_le c, add_zero, Nat.cast_sub c, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 c))]
  have := (div_mem (x - x' + (x' - x)) (3 ^ 1887)).2
  rwa [← e, Nat.cast_pow, Nat.cast_ofNat, ← Nat.cast_add_one] at this
theorem sizeUp_spec {a b : ℕ} (hab : a ^ 2 + b ^ 2 ≤ 1340 ^ 2) : ‖transformOf μ ((a + b * Complex.I) / 243)‖ ≤ sizeUp (scaled T) a b / 3 ^ 16 := by
  have v := value_near h hab
  rw [sizeUp]
  generalize horner a b (scaled T) 0 0 0 0 = r at *
  obtain ⟨x, x', y, y'⟩ := r
  simp only [forceN_eq]
  have p := abs_le_div x x'; have q := abs_le_div y y'
  generalize (x - x' + (x' - x)) / 3 ^ 1887 + 1 = u at *
  generalize (y - y' + (y' - y)) / 3 ^ 1887 + 1 = w at *
  have n : ‖parts4 (x, x', y, y')‖ ≤ 3 ^ 1887 * rootUp (u * u + w * w) := by
    rw [div_le_iff₀ (by positivity)] at p q
    rw [parts4, Complex.norm_add_mul_I]
    refine le_trans (sqrt_le_sqrt (y := (3 ^ 1887) ^ 2 * (u * u + w * w : ℕ)) ?_) ?_
    · have p2 := pow_le_pow_left₀ (abs_nonneg _) p 2; have q2 := pow_le_pow_left₀ (abs_nonneg _) q 2
      rw [sq_abs] at p2 q2
      generalize (3 : ℝ) ^ 1887 = N at *
      push_cast; nlinarith
    · rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_rootUp _) (by positivity)
  refine (norm_le_insert' _ (parts4 (x, x', y, y') / 3 ^ 1903)).trans ?_
  rw [norm_div, norm_pow, Complex.norm_ofNat, Nat.cast_add, Nat.cast_ofNat, add_div _ (12 : ℝ)]
  refine add_le_add ?_ v
  rw [show (3 : ℝ) ^ 1903 = 3 ^ 1887 * 3 ^ 16 from pow_add 3 1887 16, div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc, mul_comm _ ((3 : ℝ) ^ 1887)]
  exact mul_le_mul_of_nonneg_right n (by positivity)
omit h in
theorem transform_real (z : ℝ) : transformOf μ z = (∫ y, exp (z * y) ∂μ : ℝ) := by rw [transformOf, ← integral_complex_ofReal]; simp
/-- The value on the real line. -/
theorem real_near {a : ℕ} (ha : a ≤ 1340) : |∫ y, exp (a / 243 * y) ∂μ - (horner a 0 (scaled T) 0 0 0 0).1 / 3 ^ 1887 / 3 ^ 16| ≤ 12 / 3 ^ 16 := by
  have v := value_near h (a := a) (b := 0) (by simpa using Nat.pow_le_pow_left ha 2)
  rw [show ((a + (0 : ℕ) * Complex.I) / 243 : ℂ) = ((a / 243 : ℝ) : ℂ) by simp, transform_real, parts4, horner_real] at v
  generalize (horner a 0 (scaled T) 0 0 0 0).1 = x at *
  have e : (((x : ℝ) - ((0 : ℕ) : ℝ) : ℝ) : ℂ) + (((0 : ℕ) - ((0 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I = ((x : ℝ) : ℂ) := by simp
  rwa [e, show ((x : ℝ) : ℂ) / 3 ^ 1903 = ((x / 3 ^ 1903 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show (3 : ℝ) ^ 1903 = 3 ^ 1887 * 3 ^ 16 from pow_add 3 1887 16, ← div_div] at v
omit h in
theorem value_mem (l : List ℕ) (a : ℕ) : (value l a : ℝ) ≤ (horner a 0 l 0 0 0 0).1 / 3 ^ 1887 ∧ ((horner a 0 l 0 0 0 0).1 / 3 ^ 1887 : ℝ) ≤ value l a + 1 := by
  have := div_mem (horner a 0 l 0 0 0 0).1 (3 ^ 1887)
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this
theorem realUp_spec {a : ℕ} (ha : a ≤ 1340) : ∫ y, exp (a / 243 * y) ∂μ ≤ realUp (scaled T) a := by
  have v := (abs_le.1 (real_near h ha)).2; have w := (value_mem (scaled T) a).2
  rw [realUp, Rat.mkRat_eq_div]
  generalize ((horner a 0 (scaled T) 0 0 0 0).1 / 3 ^ 1887 : ℝ) = x at *
  push_cast; linarith
theorem realDown_spec {a : ℕ} (ha : a ≤ 1340) : realDown (scaled T) a ≤ ∫ y, exp (a / 243 * y) ∂μ := by
  have v := (abs_le.1 (real_near h ha)).1; have w := (value_mem (scaled T) a).1
  rw [realDown, Rat.mkRat_eq_div]
  generalize ((horner a 0 (scaled T) 0 0 0 0).1 / 3 ^ 1887 : ℝ) = x at *
  push_cast; linarith

/-! ## The cells -/
theorem transform_chord (z x c : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖transformOf μ (z + (4 / 243 * θ + x : ℝ) * Complex.I)‖ ≤ (1 - θ) * ‖transformOf μ (z + x * Complex.I)‖ +
      θ * ‖transformOf μ (z + (x + 4 / 243 : ℝ) * Complex.I)‖ + (∫ y, exp (z * y) * (60 / 243 * y - c) ^ 2 ∂μ) / 1800 := by
  have e : transformOf μ (z + (4 / 243 * θ + x : ℝ) * Complex.I) =
      (1 - θ : ℝ) * Complex.exp (Complex.I * (θ * c / 15 : ℝ)) * transformOf μ (z + x * Complex.I) +
      θ * Complex.exp (Complex.I * (-((1 - θ) * c / 15) : ℝ)) * transformOf μ (z + (x + 4 / 243 : ℝ) * Complex.I) +
      ∫ y : ℝ, Complex.exp ((z + (4 / 243 * θ + x : ℝ) * Complex.I) * y) *
        (1 - (1 - θ : ℝ) * Complex.exp (Complex.I * (-(θ * ((60 / 243 * y - c) / 15)) : ℝ)) -
          θ * Complex.exp (Complex.I * ((1 - θ) * ((60 / 243 * y - c) / 15) : ℝ))) ∂μ := by
    unfold transformOf
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h.integrable (by fun_prop)) (h.integrable (by fun_prop)),
      ← integral_add (h.integrable (by fun_prop)) (h.integrable (by fun_prop))]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have a : Complex.exp (Complex.I * (θ * c / 15 : ℝ)) * Complex.exp ((z + x * Complex.I) * y) =
        Complex.exp ((z + (4 / 243 * θ + x : ℝ) * Complex.I) * y) *
          Complex.exp (Complex.I * (-(θ * ((60 / 243 * y - c) / 15)) : ℝ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have b : Complex.exp (Complex.I * (-((1 - θ) * c / 15) : ℝ)) * Complex.exp ((z + (x + 4 / 243 : ℝ) * Complex.I) * y) =
        Complex.exp ((z + (4 / 243 * θ + x : ℝ) * Complex.I) * y) *
          Complex.exp (Complex.I * ((1 - θ) * ((60 / 243 * y - c) / 15) : ℝ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (-(1 - θ : ℝ) : ℂ) * a - θ * b
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq ?_) ?_)
  · simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, Complex.norm_real, Real.norm_of_nonneg hθ.1,
      Real.norm_of_nonneg (sub_nonneg.2 hθ.2), mul_one]
  · rw [← integral_div]
    refine norm_integral_le_of_norm_le (h.integrable (by fun_prop)) (.of_forall fun y => ?_)
    rw [norm_mul, norm_exp_line, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((turn_chord hθ _).trans_eq (by ring)) (exp_pos _).le
theorem bend_spec {a : ℕ} {E : ℚ} (ha : 60 ≤ a ∧ a ≤ 1200) (hE : 0 < E) :
    (∫ y, exp (a / 243 * y) * (60 / 243 * y - log E) ^ 2 ∂μ) / (1800 : ℝ) ≤
      ru ((realUp (scaled T) (a + 60) / E + E * realUp (scaled T) (a - 60) - 2 * realDown (scaled T) a) / 1800) := by
  have p := realUp_spec h (a := a + 60) (by omega)
  have q := realUp_spec h (a := a - 60) (by omega)
  have r := realDown_spec h (a := a) (by omega)
  generalize realUp (scaled T) (a + 60) = P at *
  generalize realUp (scaled T) (a - 60) = Q at *
  generalize realDown (scaled T) a = R at *
  have hE' : (0 : ℝ) < E := Rat.cast_pos.2 hE
  refine le_ru' ?_
  have : ∫ y, exp (a / 243 * y) * (60 / 243 * y - log E) ^ 2 ∂μ ≤
      (∫ y, exp ((a + 60 : ℕ) / 243 * y) ∂μ) / E + E * ∫ y, exp ((a - 60 : ℕ) / 243 * y) ∂μ - 2 * ∫ y, exp (a / 243 * y) ∂μ := by
    rw [← integral_div, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h.integrable (by fun_prop)) (h.integrable (by fun_prop)),
      ← integral_sub (h.integrable (by fun_prop)) (h.integrable (by fun_prop))]
    refine integral_mono (h.integrable (by fun_prop)) (h.integrable (by fun_prop)) fun y => ?_
    refine (mul_le_mul_of_nonneg_left (sq_le_exp _) (exp_pos _).le).trans_eq ?_
    rw [Nat.cast_sub ha.1, Nat.cast_add, neg_sub, exp_sub, exp_sub, exp_log hE', add_div, sub_div, add_mul, sub_mul, exp_add, exp_sub,
      Nat.cast_ofNat]
    ring
  push_cast
  gcongr
  refine this.trans ?_
  gcongr
theorem transform_continuous (z : ℝ) : Continuous fun x : ℝ => transformOf μ (z + x * Complex.I) :=
  continuous_of_dominated (bound := fun y => exp (z * y)) (fun x => Continuous.aestronglyMeasurable (by fun_prop))
    (fun x => .of_forall fun y => (norm_exp_line z x y).le) (h.integrable (by fun_prop)) (.of_forall fun y => by fun_prop)
theorem transform_le (z x : ℝ) : ‖transformOf μ (z + x * Complex.I)‖ ≤ ∫ y, exp (z * y) ∂μ :=
  norm_integral_le_of_norm_le (h.integrable (by fun_prop)) (.of_forall fun y => (norm_exp_line z x y).le)

/-- On each cell of width `4/243` the size of the transform lies below its chord plus `bend`, and the normal factor below the chord of the
exponential of its tangent. Beyond 4 the size is at most its value on the real line. -/
theorem cells_spec {a n : ℕ} {E α e η m : ℚ} (ha : 60 ≤ a ∧ a ≤ 1200) (hE : 0 < E) (hα : 0 ≤ α) (he : 0 ≤ e) (hη : 0 < η)
    (hm : α * realUp (scaled T) a + e ≤ m) :
    let bend := ru ((realUp (scaled T) (a + 60) / E + E * realUp (scaled T) (a - 60) - 2 * realDown (scaled T) a) / 1800)
    let sizes := (List.range 244).map fun j => sizeAt (scaled T) a (4 * j)
    ∫ x in Set.Ioi (0 : ℝ), exp (-(η * x ^ 2) / 2) * (α * ‖transformOf μ (a / 243 + x * Complex.I)‖ + e) ^ n ≤
      (cellSum (ru (1 - η * (8 / 59049) + (η * (8 / 59049)) ^ 2 / 2)) (sizes.map fun r => ru ((α * (mkRat r (3 ^ 16) + bend) + e) ^ n)) 1 1 0 *
        (2 / 729) + m ^ n * expUp (-8 * η) / (4 * η) : ℚ) := by
  intro bend sizes
  have hb : _ ≤ (bend : ℝ) := bend_spec h ha hE
  clear_value bend
  have α0 : (0 : ℝ) ≤ α := Rat.cast_nonneg.2 hα
  have e0 : (0 : ℝ) ≤ e := Rat.cast_nonneg.2 he
  have b0 : (0 : ℝ) ≤ bend := le_trans (div_nonneg (integral_nonneg fun y => by positivity) (by norm_num)) hb
  have z : (a / 243 : ℂ) = (a / 243 : ℝ) := by push_cast; rfl
  rw [z, bind_pure_comp, List.map_eq_map, List.map_map, List.map_map]
  refine line_cells_le (by have := transform_continuous h (a / 243); fun_prop) (fun x => by positivity) hη (fun x => ?_) fun j hj θ hθ => ?_
  · have := (transform_le h (a / 243) x).trans (realUp_spec h (a := a) (by omega))
    have hm : (α * realUp (scaled T) a + e : ℝ) ≤ m := by exact_mod_cast hm
    rw [Rat.cast_pow]
    generalize realUp (scaled T) a = U at *
    exact pow_le_pow_left₀ (by positivity) (le_trans (by gcongr) hm) _
  · have size (i : ℕ) (hi : i ≤ 243) : ‖transformOf μ ((a / 243 : ℝ) + (4 / 243 * i : ℝ) * Complex.I)‖ ≤
        (mkRat (sizeAt (scaled T) a (4 * i)) (3 ^ 16) : ℚ) := by
      rw [sizeAt]
      split_ifs with far
      swap
      · exact (transform_le h ..).trans ((realUp_spec h (a := a) (by omega)).trans_eq (by rw [realUp]; push_cast; rfl))
      have := sizeUp_spec h far
      rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
      convert this using 3
      push_cast; ring
    have p := size j hj.le; have q := size (j + 1) hj
    have c := transform_chord h (a / 243) (4 / 243 * j) (log E) hθ
    rw [Nat.cast_add_one, mul_add, mul_one] at q
    simp only [Function.comp_apply]
    generalize mkRat (sizeAt (scaled T) a (4 * j)) (3 ^ 16) = R at *
    generalize mkRat (sizeAt (scaled T) a (4 * (j + 1))) (3 ^ 16) = R' at *
    have θ0 := hθ.1; have θ1 := sub_nonneg.2 hθ.2
    have R0 := (norm_nonneg _).trans p; have R1 := (norm_nonneg _).trans q
    have c' : ‖transformOf μ ((a / 243 : ℝ) + (4 / 243 * θ + 4 / 243 * j : ℝ) * Complex.I)‖ ≤ (1 - θ) * R + θ * R' + bend :=
      c.trans (by gcongr)
    refine (pow_le_pow_left₀ (by positivity) ?_ n).trans (((convexOn_pow n).2 (x := (α * (R + bend) + e : ℝ)) (y := (α * (R' + bend) + e : ℝ))
      (by rw [Set.mem_Ici]; positivity) (by rw [Set.mem_Ici]; positivity) θ1 θ0 (by ring)).trans ?_)
    · simp only [smul_eq_mul]
      exact (add_le_add_left (mul_le_mul_of_nonneg_left c' α0) _).trans_eq (by ring)
    · simp only [smul_eq_mul]
      gcongr <;> exact le_ru' (by push_cast; rfl)

end Glaze.Game.Joined.Qty
