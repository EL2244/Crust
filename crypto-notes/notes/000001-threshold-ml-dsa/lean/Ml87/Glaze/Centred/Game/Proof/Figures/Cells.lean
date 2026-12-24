import Ml87.Glaze.Centred.Game.Proof.Figures.Series
-- A copy of `Glaze.Centred.Game.Proof.Figures.Cells` at the constants of ML-DSA-87.
/-! # The integral over the size of the transform, cell by cell -/
noncomputable section
namespace Glaze.Game.Qty
open MeasureTheory ProbabilityTheory Real Finset Glaze.Proof.Table Pingo.Scores.Proof

/-! ## The transform lies near its chord -/
theorem turn_rest (u : ℝ) : ‖Complex.exp (Complex.I * u) - 1 - Complex.I * u‖ ≤ u ^ 2 / 2 := by
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * u * t) - Complex.I * u * t)
      (Complex.I * u * (Complex.exp (Complex.I * u * t) - 1)) t := by
    have h := (hasDerivAt_id (t : ℂ)).const_mul (Complex.I * u)
    exact (h.cexp.sub h).comp_ofReal.congr_deriv (by simp only [id]; ring)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => d t) (Continuous.intervalIntegrable (by fun_prop) _ _)
  calc _ = ‖∫ t in (0 : ℝ)..1, Complex.I * u * (Complex.exp (Complex.I * u * t) - 1)‖ := by rw [e]; congr 1; simp; ring
    _ ≤ ∫ t in (0 : ℝ)..1, u ^ 2 * t := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall fun t ht => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
      have := norm_exp_I_mul_ofReal_sub_one_le (x := u * t)
      rw [Complex.ofReal_mul, ← mul_assoc, norm_mul, Real.norm_of_nonneg ht.1.le, Real.norm_eq_abs] at this
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, ← sq_abs u, sq, mul_assoc |u|]
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
theorem turn_chord {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) (v : ℝ) :
    ‖1 - (1 - θ : ℝ) * Complex.exp (Complex.I * (-(θ * v) : ℝ)) - θ * Complex.exp (Complex.I * ((1 - θ) * v : ℝ))‖ ≤ v ^ 2 / 8 := by
  have a := turn_rest (-(θ * v)); have b := turn_rest ((1 - θ) * v)
  have p := h.1; have q := sub_nonneg.2 h.2
  calc _ = ‖(1 - θ : ℝ) * (Complex.exp (Complex.I * (-(θ * v) : ℝ)) - 1 - Complex.I * (-(θ * v) : ℝ)) +
        θ * (Complex.exp (Complex.I * ((1 - θ) * v : ℝ)) - 1 - Complex.I * ((1 - θ) * v : ℝ))‖ := by
        rw [← norm_neg]; congr 1; push_cast; ring
    _ ≤ (1 - θ) * ((-(θ * v)) ^ 2 / 2) + θ * (((1 - θ) * v) ^ 2 / 2) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg p, Real.norm_of_nonneg q]
        gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (2 * θ - 1)) (sq_nonneg v)]
theorem norm_exp_line (z x y : ℝ) : ‖Complex.exp ((z + x * Complex.I) * y)‖ = exp (z * y) := by rw [Complex.norm_exp]; simp
theorem transform_chord (z x c : ℝ) {θ : ℝ} (h : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖bareTransform (z + (4 / 243 * θ + x : ℝ) * Complex.I)‖ ≤ (1 - θ) * ‖bareTransform (z + x * Complex.I)‖ +
      θ * ‖bareTransform (z + (x + 4 / 243 : ℝ) * Complex.I)‖ + (∫ y, exp (z * y) * (60 / 243 * y - c) ^ 2 ∂bare) / 1800 := by
  have e : bareTransform (z + (4 / 243 * θ + x : ℝ) * Complex.I) =
      (1 - θ : ℝ) * Complex.exp (Complex.I * (θ * c / 15 : ℝ)) * bareTransform (z + x * Complex.I) +
      θ * Complex.exp (Complex.I * (-((1 - θ) * c / 15) : ℝ)) * bareTransform (z + (x + 4 / 243 : ℝ) * Complex.I) +
      ∫ y : ℝ, Complex.exp ((z + (4 / 243 * θ + x : ℝ) * Complex.I) * y) *
        (1 - (1 - θ : ℝ) * Complex.exp (Complex.I * (-(θ * ((60 / 243 * y - c) / 15)) : ℝ)) -
          θ * Complex.exp (Complex.I * ((1 - θ) * ((60 / 243 * y - c) / 15) : ℝ))) ∂bare := by
    unfold bareTransform
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (integrable_bare (by fun_prop)) (integrable_bare (by fun_prop)),
      ← integral_add (integrable_bare (by fun_prop)) (integrable_bare (by fun_prop))]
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
  · simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, Complex.norm_real, Real.norm_of_nonneg h.1,
      Real.norm_of_nonneg (sub_nonneg.2 h.2), mul_one]
  · rw [← integral_div]
    refine norm_integral_le_of_norm_le (integrable_bare (by fun_prop)) (.of_forall fun y => ?_)
    rw [norm_mul, norm_exp_line, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((turn_chord h _).trans_eq (by ring)) (exp_pos _).le
theorem sq_le_exp (t : ℝ) : t ^ 2 ≤ exp t + exp (-t) - 2 := by
  have a : (t / 2) ^ 2 ≤ sinh (t / 2) ^ 2 := sq_le_sq.2 (by rw [abs_sinh]; exact self_le_sinh_iff.2 (abs_nonneg _))
  have b := cosh_two_mul (t / 2)
  rw [cosh_sq, show 2 * (t / 2) = t by ring, cosh_eq] at b
  linarith
theorem bend_spec {a : ℕ} {E : ℚ} (ha : 60 ≤ a ∧ a ≤ 870) (hE : 0 < E) :
    (∫ y, exp (a / 243 * y) * (60 / 243 * y - log E) ^ 2 ∂bare) / (1800 : ℝ) ≤
      ru ((realUp coefs (a + 60) / E + E * realUp coefs (a - 60) - 2 * realDown coefs a) / 1800) := by
  have p := realUp_spec (a := a + 60) (by omega)
  have q := realUp_spec (a := a - 60) (by omega)
  have r := realDown_spec (a := a) (by omega)
  generalize realUp coefs (a + 60) = P at *
  generalize realUp coefs (a - 60) = Q at *
  generalize realDown coefs a = R at *
  have hE' : (0 : ℝ) < E := Rat.cast_pos.2 hE
  refine le_ru' ?_
  have : ∫ y, exp (a / 243 * y) * (60 / 243 * y - log E) ^ 2 ∂bare ≤
      (∫ y, exp ((a + 60 : ℕ) / 243 * y) ∂bare) / E + E * ∫ y, exp ((a - 60 : ℕ) / 243 * y) ∂bare - 2 * ∫ y, exp (a / 243 * y) ∂bare := by
    rw [← integral_div, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (integrable_bare (by fun_prop)) (integrable_bare (by fun_prop)),
      ← integral_sub (integrable_bare (by fun_prop)) (integrable_bare (by fun_prop))]
    refine integral_mono (integrable_bare (by fun_prop)) (integrable_bare (by fun_prop)) fun y => ?_
    refine (mul_le_mul_of_nonneg_left (sq_le_exp _) (exp_pos _).le).trans_eq ?_
    rw [Nat.cast_sub ha.1, Nat.cast_add, neg_sub, exp_sub, exp_sub, exp_log hE', add_div, sub_div, add_mul, sub_mul, exp_add, exp_sub,
      Nat.cast_ofNat]
    ring
  push_cast
  gcongr
  refine this.trans ?_
  gcongr
theorem transform_continuous (z : ℝ) : Continuous fun x : ℝ => bareTransform (z + x * Complex.I) :=
  continuous_of_dominated (bound := fun y => exp (z * y)) (fun x => Continuous.aestronglyMeasurable (by fun_prop))
    (fun x => .of_forall fun y => (norm_exp_line z x y).le) (integrable_bare (by fun_prop)) (.of_forall fun y => by fun_prop)
theorem transform_le (z x : ℝ) : ‖bareTransform (z + x * Complex.I)‖ ≤ ∫ y, exp (z * y) ∂bare :=
  norm_integral_le_of_norm_le (integrable_bare (by fun_prop)) (.of_forall fun y => (norm_exp_line z x y).le)

/-! ## The sum over cells -/
theorem line_cell_le {F : ℝ → ℝ} (hF : Continuous F) {x δ A A' p p' : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) 1, F (δ * θ + x) ≤ ((1 - θ) * A + θ * A') * ((1 - θ) * p + θ * p')) :
    ∫ t in x..x + δ, F t ≤ δ / 6 * (2 * A * p + A * p' + A' * p + 2 * A' * p') := by
  have e := intervalIntegral.mul_integral_comp_mul_add (f := F) (a := 0) (b := 1) δ x
  rw [mul_zero, zero_add, mul_one, add_comm δ] at e
  have d (θ : ℝ) : HasDerivAt (fun θ : ℝ => A * p * θ + (A * (p' - p) + (A' - A) * p) * θ ^ 2 / 2 + (A' - A) * (p' - p) * θ ^ 3 / 3)
      (((1 - θ) * A + θ * A') * ((1 - θ) * p + θ * p')) θ := by
    exact ((((hasDerivAt_id θ).const_mul (A * p)).add (((hasDerivAt_pow 2 θ).const_mul (A * (p' - p) + (A' - A) * p)).div_const 2)).add
      (((hasDerivAt_pow 3 θ).const_mul ((A' - A) * (p' - p))).div_const 3)).congr_deriv (by push_cast; ring)
  have m := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (Continuous.intervalIntegrable (by fun_prop) _ _)] at m
  rw [← e]
  exact (mul_le_mul_of_nonneg_left m hδ).trans_eq (by ring)
theorem cellSum_spec {w : ℚ} {u : ℝ} (hw : exp (-u) ≤ w) {I : ℕ → ℝ} {P : ℕ → ℚ} {N : ℕ}
    (hI : ∀ i < N, ∀ A A' : ℝ, exp (-(u * i ^ 2)) ≤ A → exp (-(u * (i ^ 2 + 2 * i))) ≤ A' →
      I i ≤ 2 * A * P i + A * P (i + 1) + A' * P i + 2 * A' * P (i + 1)) (k : ℕ) :
    ∀ (j : ℕ) (A step acc : ℚ), j + k ≤ N → exp (-(u * j ^ 2)) ≤ A → exp (-(u * (2 * j))) ≤ step →
      acc + ∑ i ∈ range k, I (j + i) ≤ cellSum w ((List.range' j (k + 1)).map P) A step acc := by
  induction k with
  | zero => intro j A step acc _ _ _; simp [cellSum]
  | succ k ih =>
    intro j A step acc hj hA hs
    have w0 := (exp_pos _).le.trans hw
    have a : exp (-(u * (j ^ 2 + 2 * j))) ≤ ru (A * step) := le_ru' (by
      rw [mul_add, neg_add, exp_add, Rat.cast_mul]
      exact mul_le_mul hA hs (exp_pos _).le ((exp_pos _).le.trans hA))
    have b : exp (-(u * (j + 1 : ℕ) ^ 2)) ≤ ru (ru (A * step) * w) := le_ru' (by
      rw [show -(u * (j + 1 : ℕ) ^ 2) = -(u * (j ^ 2 + 2 * j)) + -u by push_cast; ring, exp_add, Rat.cast_mul]
      exact mul_le_mul a hw (exp_pos _).le ((exp_pos _).le.trans a))
    have c : exp (-(u * (2 * (j + 1 : ℕ)))) ≤ ru (step * w * w) := le_ru' (by
      rw [show -(u * (2 * (j + 1 : ℕ))) = -(u * (2 * j)) + -u + -u by push_cast; ring, exp_add, exp_add, Rat.cast_mul, Rat.cast_mul]
      have s0 := (exp_pos _).le.trans hs
      gcongr)
    rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, cellSum]
    simp only [forceQ_eq]
    rw [← List.map_cons, ← List.range'_succ, sum_range_succ']
    refine le_trans ?_ (ih (j + 1) _ _ _ (by omega) b c)
    rw [add_comm (∑ i ∈ range k, _), ← add_assoc]
    refine add_le_add (le_ru' ?_) (le_of_eq (sum_congr rfl fun i _ => by rw [add_assoc, add_comm 1]))
    have := hI j (by omega) _ _ hA a
    push_cast
    rw [add_zero]; linarith
theorem line_cells_le {F : ℝ → ℝ} {η m : ℚ} {P : ℕ → ℚ} (hF : Continuous F) (h0 : ∀ x, 0 ≤ F x) (hη : 0 < η) (hm : ∀ x, F x ≤ m)
    (hP : ∀ j : ℕ, j < 243 → ∀ θ ∈ Set.Icc (0 : ℝ) 1, F (4 / 243 * θ + 4 / 243 * j) ≤ (1 - θ) * P j + θ * P (j + 1)) :
    ∫ x in Set.Ioi (0 : ℝ), exp (-(η * x ^ 2) / 2) * F x ≤
      (cellSum (ru (1 - η * (8 / 59049) + (η * (8 / 59049)) ^ 2 / 2)) ((List.range 244).map P) 1 1 0 * (2 / 729) +
        m * expUp (-8 * η) / (4 * η) : ℚ) := by
  have η0 : (0 : ℝ) < η := Rat.cast_pos.2 hη
  have m0 := (h0 0).trans (hm 0)
  have cont : Continuous fun x : ℝ => exp (-(η * x ^ 2) / 2) * F x := by fun_prop
  have hw : exp (-(η * (8 / 59049) : ℝ)) ≤ ru (1 - η * (8 / 59049) + (η * (8 / 59049)) ^ 2 / 2) := le_ru' (by
    push_cast
    have u0 : (0 : ℝ) ≤ η * (8 / 59049) := by positivity
    generalize (η * (8 / 59049) : ℝ) = u at *
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg u0) (by nlinarith))
    nlinarith [sq_nonneg (u ^ 2)])
  have s := cellSum_spec hw (I := fun j => 729 / 2 * ∫ x in (4 / 243 * j : ℝ)..4 / 243 * (j + 1 : ℕ), exp (-(η * x ^ 2) / 2) * F x)
    (P := P) (N := 243) (fun j hj A A' hA hA' => by
      rw [Nat.cast_add_one, mul_add, mul_one]
      refine (mul_le_mul_of_nonneg_left (line_cell_le (A := A) (A' := A') (p := P j) (p' := P (j + 1)) cont (by norm_num) fun θ h => ?_)
        (by norm_num)).trans_eq (by ring)
      have p := h.1; have q := sub_nonneg.2 h.2
      have t : exp (-(η * (4 / 243 * θ + 4 / 243 * j) ^ 2) / 2) ≤ (1 - θ) * A + θ * A' := by
        refine le_trans (exp_le_exp.2 ?_) ((convexOn_exp.2 (x := -(η * (8 / 59049) * j ^ 2)) (y := -(η * (8 / 59049) * (j ^ 2 + 2 * j)))
          trivial trivial q p (by ring)).trans ?_)
        · simp only [smul_eq_mul]; nlinarith [mul_nonneg η0.le (sq_nonneg θ)]
        · simp only [smul_eq_mul]; gcongr
      exact mul_le_mul t (hP j hj θ h) (h0 _) ((exp_pos _).le.trans t)) 243 0 1 1 0 le_rfl (by simp) (by simp)
  rw [show List.range 244 = List.range' 0 (243 + 1) from List.range_eq_range']
  generalize cellSum _ _ 1 1 0 = S at *
  simp only [zero_add, Rat.cast_zero, ← mul_sum] at s
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (4 / 243 * j : ℝ)) fun _ _ => cont.intervalIntegrable _ _] at s
  norm_num only at s
  have far (x : ℝ) : exp (-(η * x ^ 2) / 2) * F x ≤ m * exp (8 * η) * exp (-(4 * η) * x) := by
    rw [mul_assoc, ← exp_add, mul_comm]
    exact mul_le_mul (hm x) (exp_le_exp.2 (by nlinarith [mul_nonneg η0.le (sq_nonneg (x - 4))])) (exp_pos _).le m0
  have i := (integrableOn_exp_mul_Ioi (a := -(4 * η : ℝ)) (by linarith) 4).const_mul (m * exp (8 * η))
  have i' : IntegrableOn (fun x : ℝ => exp (-(η * x ^ 2) / 2) * F x) (Set.Ioi 4) :=
    i.mono' cont.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (h0 x))]; exact far x)
  have t := integral_mono i' i far
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), neg_div_neg_eq, ← mul_div_assoc, mul_assoc, ← exp_add,
    show (8 * η + -(4 * η) * 4 : ℝ) = (-8 * η : ℚ) by push_cast; ring] at t
  have x := le_expUp (x := -8 * η) (by linarith)
  generalize expUp (-8 * η) = X at *
  rw [← intervalIntegral.integral_interval_add_Ioi' (cont.intervalIntegrable 0 4) i']
  push_cast at *
  refine add_le_add (by linarith) (t.trans ?_)
  gcongr

/-- On each cell of width `4/243` the size of the transform lies below its chord plus `bend`, and the normal factor below the chord of the
exponential of its tangent. Beyond 4 the size is at most its value on the real line. -/
theorem cells_spec {a n : ℕ} {E α e η m : ℚ} (ha : 60 ≤ a ∧ a ≤ 870) (hE : 0 < E) (hα : 0 ≤ α) (he : 0 ≤ e) (hη : 0 < η)
    (hm : α * realUp coefs a + e ≤ m) :
    let bend := ru ((realUp coefs (a + 60) / E + E * realUp coefs (a - 60) - 2 * realDown coefs a) / 1800)
    let sizes := (List.range 244).map fun j => sizeUp coefs a (4 * j)
    ∫ x in Set.Ioi (0 : ℝ), exp (-(η * x ^ 2) / 2) * (α * ‖bareTransform (a / 243 + x * Complex.I)‖ + e) ^ n ≤
      (cellSum (ru (1 - η * (8 / 59049) + (η * (8 / 59049)) ^ 2 / 2)) (sizes.map fun r => ru ((α * (mkRat r (3 ^ 40) + bend) + e) ^ n)) 1 1 0 *
        (2 / 729) + m ^ n * expUp (-8 * η) / (4 * η) : ℚ) := by
  intro bend sizes
  have hb : _ ≤ (bend : ℝ) := bend_spec ha hE
  clear_value bend
  have α0 : (0 : ℝ) ≤ α := Rat.cast_nonneg.2 hα
  have e0 : (0 : ℝ) ≤ e := Rat.cast_nonneg.2 he
  have b0 : (0 : ℝ) ≤ bend := le_trans (div_nonneg (integral_nonneg fun y => by positivity) (by norm_num)) hb
  have z : (a / 243 : ℂ) = (a / 243 : ℝ) := by push_cast; rfl
  rw [z, bind_pure_comp, List.map_eq_map, List.map_map, List.map_map]
  refine line_cells_le (by have := transform_continuous (a / 243); fun_prop) (fun x => by positivity) hη (fun x => ?_) fun j hj θ h => ?_
  · have := (transform_le (a / 243) x).trans (realUp_spec (a := a) (by omega))
    have hm : (α * realUp coefs a + e : ℝ) ≤ m := by exact_mod_cast hm
    rw [Rat.cast_pow]
    generalize realUp coefs a = U at *
    exact pow_le_pow_left₀ (by positivity) (le_trans (by gcongr) hm) _
  · have size (i : ℕ) (hi : i ≤ 243) : ‖bareTransform ((a / 243 : ℝ) + (4 / 243 * i : ℝ) * Complex.I)‖ ≤
        (mkRat (sizeUp coefs a (4 * i)) (3 ^ 40) : ℚ) := by
      have := sizeUp_spec (a := a) (b := 4 * i) (by nlinarith [ha.2])
      rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
      convert this using 3
      push_cast; ring
    have p := size j hj.le; have q := size (j + 1) hj
    have c := transform_chord (a / 243) (4 / 243 * j) (log E) h
    rw [Nat.cast_add_one, mul_add, mul_one] at q
    simp only [Function.comp_apply]
    generalize mkRat (sizeUp coefs a (4 * j)) (3 ^ 40) = R at *
    generalize mkRat (sizeUp coefs a (4 * (j + 1))) (3 ^ 40) = R' at *
    have θ0 := h.1; have θ1 := sub_nonneg.2 h.2
    have R0 := (norm_nonneg _).trans p; have R1 := (norm_nonneg _).trans q
    have c' : ‖bareTransform ((a / 243 : ℝ) + (4 / 243 * θ + 4 / 243 * j : ℝ) * Complex.I)‖ ≤ (1 - θ) * R + θ * R' + bend :=
      c.trans (by gcongr)
    refine (pow_le_pow_left₀ (by positivity) ?_ n).trans (((convexOn_pow n).2 (x := (α * (R + bend) + e : ℝ)) (y := (α * (R' + bend) + e : ℝ))
      (by rw [Set.mem_Ici]; positivity) (by rw [Set.mem_Ici]; positivity) θ1 θ0 (by ring)).trans ?_)
    · simp only [smul_eq_mul]
      exact (add_le_add_left (mul_le_mul_of_nonneg_left c' α0) _).trans_eq (by ring)
    · simp only [smul_eq_mul]
      gcongr <;> exact le_ru' (by push_cast; rfl)

end Glaze.Game.Qty
