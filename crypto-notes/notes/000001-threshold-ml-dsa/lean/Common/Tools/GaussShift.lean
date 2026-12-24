import Common.Tools.GaussVec
import Common.Tools.Renyi
/-! # Gaussians with different centres: ratio, Rényi divergence and statistical distance -/
noncomputable section
open Real Finset
open scoped ENNReal
namespace Common.Gauss
variable {m : ℕ} {β : Type}

/-! ## The ratio of masses -/

/-- The ratio that rejection sampling corrects: a centred Gaussian over one centred at an integer vector `v`. -/
theorem each_gauss_ratio {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) (v z : Fin m → ℤ) :
    (each m fun i => gauss (s i)) z = .ofReal (exp (∑ i, (-2 * z i * v i + (v i : ℝ) ^ 2) / (2 * s i ^ 2))) *
      (each m fun i => gauss (s i) (v i)) z := by
  rw [each_apply, each_apply, exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← gauss_shift (hs i), gauss_ratio (hs i) 0 (z i) (z i - v i)]
  congr 4; push_cast; ring

/-- For one width it is `exp((-2⟨z, v⟩ + ‖v‖²)/(2s²))`. -/
theorem each_gauss_ratio' {s : ℝ} (hs : s ≠ 0) (v z : Fin m → ℤ) :
    (each m fun _ => gauss s) z = .ofReal (exp ((-2 * ∑ i, (z i : ℝ) * v i + ∑ i, (v i : ℝ) ^ 2) / (2 * s ^ 2))) *
      (each m fun i => gauss s (v i)) z := by
  rw [each_gauss_ratio (s := fun _ => s) (fun _ => hs) v z, ← sum_div, sum_add_distrib, mul_sum]
  simp only [mul_assoc]

/-! ## Rényi divergence -/

/-- The Rényi sum of two Gaussians of one width, exactly. -/
theorem renyi_gauss_eq {s : ℝ} (hs : s ≠ 0) (a u v : ℝ) : renyi a (gauss s u) (gauss s v) =
    .ofReal (exp (a * (a - 1) * (u - v) ^ 2 / (2 * s ^ 2)) * theta s (a * u + (1 - a) * v) /
      (theta s u ^ a * theta s v ^ (1 - a))) := by
  have tu := theta_pos' hs u
  have tv := theta_pos' hs v
  have e : ∀ x : ℤ, gauss s u x ^ a * gauss s v x ^ (1 - a) =
      .ofReal (exp (a * (a - 1) * (u - v) ^ 2 / (2 * s ^ 2)) / (theta s u ^ a * theta s v ^ (1 - a)) *
        rho s (x - (a * u + (1 - a) * v))) := fun x => by
    rw [gauss_apply hs, gauss_apply hs, ENNReal.ofReal_rpow_of_pos (div_pos (rho_pos _ _) tu),
      ENNReal.ofReal_rpow_of_pos (div_pos (rho_pos _ _) tv),
      ← ENNReal.ofReal_mul (rpow_nonneg (div_pos (rho_pos _ _) tu).le _), div_rpow (rho_pos _ _).le tu.le,
      div_rpow (rho_pos _ _).le tv.le, rho, rho, rho, ← exp_mul, ← exp_mul, div_mul_div_comm, div_mul_eq_mul_div (exp _),
      ← exp_add, ← exp_add]
    congr 3; field_simp; ring
  simp only [renyi_eq_sum, e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (by positivity) (rho_pos _ _).le)
    ((summable_rho' hs _).mul_left _), tsum_mul_left, div_mul_eq_mul_div]
  rfl

/-- For integer centres it is at most that of the continuous Gaussians. -/
theorem renyi_gauss_int {s : ℝ} (hs : s ≠ 0) (a : ℝ) (u v : ℤ) :
    renyi a (gauss s u) (gauss s v) ≤ .ofReal (exp (a * (a - 1) * ((u : ℝ) - v) ^ 2 / (2 * s ^ 2))) := by
  have t0 := theta_pos' hs 0
  have e : ∀ w : ℤ, theta s w = theta s 0 := fun w => by simpa using theta_add_int s 0 w
  rw [renyi_gauss_eq hs, e, e, ← rpow_add t0, add_sub_cancel, rpow_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ t0, ← theta_abs s, ← theta_abs s 0]
  exact mul_le_mul_of_nonneg_left (theta_le_zero (abs_pos.2 hs) _) (exp_pos _).le

/-- For real centres, above the smoothing width, it costs the further factor `((1 + δ)/(1 - δ))^a`. -/
theorem renyi_gauss_le {α s a : ℝ} (hα : 1 ≤ α) (hs : α ≤ s) (ha : 1 < a) (u v : ℝ) :
    renyi a (gauss s u) (gauss s v) ≤
      .ofReal (((1 + delta α) / (1 - delta α)) ^ a * exp (a * (a - 1) * (u - v) ^ 2 / (2 * s ^ 2))) := by
  have hs0 : 0 < s := by linarith
  have tu := theta_pos hs0 u
  have tv := theta_pos hs0 v
  rw [renyi_gauss_eq hs0.ne']
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  set w := a * u + (1 - a) * v
  have e : theta s w / (theta s u ^ a * theta s v ^ (1 - a)) = theta s w / theta s u * (theta s v / theta s u) ^ (a - 1) := by
    rw [div_rpow tv.le tu.le, rpow_sub tu, rpow_sub tv, rpow_sub tv, rpow_one, rpow_one]
    have := (rpow_pos_of_pos tu a).ne'
    have := (rpow_pos_of_pos tv a).ne'
    field_simp
  have hK : 0 < (1 + delta α) / (1 - delta α) :=
    div_pos (by linarith [delta_nonneg α]) (by linarith [delta_lt_one hα])
  rw [e, show a = 1 + (a - 1) by ring, rpow_add hK, rpow_one, add_sub_cancel_left]
  exact mul_le_mul (theta_div_le hα hs _ _)
    (rpow_le_rpow (div_pos tv tu).le (theta_div_le hα hs _ _) (by linarith)) (by positivity) hK.le

/-- Vectors with integer centres. -/
theorem renyi_each_gauss {s : Fin m → ℝ} (hs : ∀ i, s i ≠ 0) {a : ℝ} (ha : 1 < a) (u v : Fin m → ℤ) :
    renyi a (each m fun i => gauss (s i) (u i)) (each m fun i => gauss (s i) (v i)) ≤
      .ofReal (exp (a * (a - 1) * ∑ i, ((u i : ℝ) - v i) ^ 2 / (2 * s i ^ 2))) := by
  refine (renyi_each ha _ _ _).trans ?_
  rw [mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le]
  exact prod_le_prod' fun i _ => (renyi_gauss_int (hs i) a _ _).trans_eq (by rw [mul_div_assoc])

/-- A response `y + t` against the centred nonce `y`, in both directions, for `‖t‖² ≤ T`. -/
theorem renyi_shift {s T a : ℝ} (hs : s ≠ 0) (ha : 1 < a) (t : Fin m → ℤ) (ht : ∑ i, (t i : ℝ) ^ 2 ≤ T) :
    renyi a ((each m fun _ => gauss s).map (· + t)) (each m fun _ => gauss s) ≤ .ofReal (exp (a * (a - 1) * T / (2 * s ^ 2))) ∧
    renyi a (each m fun _ => gauss s) ((each m fun _ => gauss s).map (· + t)) ≤ .ofReal (exp (a * (a - 1) * T / (2 * s ^ 2))) := by
  have e := each_gauss_map_add (s := fun _ : Fin m => s) (fun _ => hs) (fun _ => 0) t
  have h1 := renyi_each_gauss (s := fun _ : Fin m => s) (fun _ => hs) ha t 0
  have h2 := renyi_each_gauss (s := fun _ : Fin m => s) (fun _ => hs) ha 0 t
  simp only [zero_add, Pi.zero_apply, Int.cast_zero, sub_zero, zero_sub, neg_sq, ← sum_div] at e h1 h2
  have hb : a * (a - 1) * ((∑ i, (t i : ℝ) ^ 2) / (2 * s ^ 2)) ≤ a * (a - 1) * T / (2 * s ^ 2) := by
    rw [mul_div_assoc]
    have : 0 ≤ a * (a - 1) := by nlinarith
    gcongr
  rw [e]
  exact ⟨h1.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 hb)), h2.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 hb))⟩

/-- The same for pairs, with a width and a bound for each part. -/
theorem renyi_shift₂ {s1 s2 T1 T2 a : ℝ} (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (ha : 1 < a) (t : Pair)
    (t1 : ∑ i, (t.1 i : ℝ) ^ 2 ≤ T1) (t2 : ∑ i, (t.2 i : ℝ) ^ 2 ≤ T2) :
    let r := ENNReal.ofReal (exp (a * (a - 1) * (T1 / (2 * s1 ^ 2) + T2 / (2 * s2 ^ 2))))
    renyi a ((gauss₂ s1 s2).map (· + t)) (gauss₂ s1 s2) ≤ r ∧ renyi a (gauss₂ s1 s2) ((gauss₂ s1 s2).map (· + t)) ≤ r := by
  intro r
  have a1 := renyi_shift h1 ha t.1 t1
  have a2 := renyi_shift h2 ha t.2 t2
  rw [each_gauss_map_add (fun _ => h1) fun _ => 0] at a1
  rw [each_gauss_map_add (fun _ => h2) fun _ => 0] at a2
  simp only [zero_add] at a1 a2
  have hr : r = .ofReal (exp (a * (a - 1) * T1 / (2 * s1 ^ 2))) * .ofReal (exp (a * (a - 1) * T2 / (2 * s2 ^ 2))) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    exact congrArg (fun y => ENNReal.ofReal (exp y)) (by ring)
  rw [gauss₂_map_add h1 h2, gauss₂_eq, indep₂_eq, indep₂_eq, hr]
  exact ⟨(renyi_bind_le_mul ha _ _ fun _ _ => (renyi_map ha ..).trans a2.1).trans (mul_le_mul_left a1.1 _),
    (renyi_bind_le_mul ha _ _ fun _ _ => (renyi_map ha ..).trans a2.2).trans (mul_le_mul_left a1.2 _)⟩

/-! ## Statistical distance -/

/-- Distance from the Rényi sum of order 2, for each `l > 0`. -/
theorem statDist_le_of_renyi_two (p q : PMF β) (hq : ∀ x, q x ≠ 0) {R l : ℝ} (hR : 0 ≤ R) (h : renyi 2 p q ≤ .ofReal R)
    (hl : 0 < l) : statDist p q ≤ l / 4 + (R - 1) / (4 * l) := by
  have point : ∀ x, p x - q x + (q x - p x) + .ofReal (1 / l) * p x ≤
      .ofReal (l / 2 + 1 / (2 * l)) * q x + .ofReal (1 / (2 * l)) * (p x ^ (2 : ℝ) / q x ^ ((2 : ℝ) - 1)) := fun x => by
    have hQ : 0 < (q x).toReal := ENNReal.toReal_pos (hq x) (q.apply_ne_top x)
    have hP : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), ← ENNReal.ofReal_toReal (q.apply_ne_top x)]
    generalize (p x).toReal = P at *
    generalize (q x).toReal = Q at *
    have e1 : ENNReal.ofReal P - .ofReal Q + (.ofReal Q - .ofReal P) = .ofReal |P - Q| := by
      rcases le_total P Q with h | h
      · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), zero_add, ← ENNReal.ofReal_sub _ hP, abs_sub_comm,
          abs_of_nonneg (by linarith)]
      · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), add_zero, ← ENNReal.ofReal_sub _ hQ.le,
          abs_of_nonneg (by linarith)]
    rw [e1, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hP (by norm_num),
      ← ENNReal.ofReal_div_of_pos hQ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (abs_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), rpow_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have key : (l / 2 + 1 / (2 * l)) * Q + 1 / (2 * l) * (P ^ 2 / Q) - (|P - Q| + 1 / l * P) =
        (l * Q - |P - Q|) ^ 2 / (2 * l * Q) := by
      rw [sub_sq (l * Q), sq_abs]; field_simp; ring
    have : 0 ≤ (l * Q - |P - Q|) ^ 2 / (2 * l * Q) := by positivity
    linarith
  have sum := ENNReal.tsum_le_tsum point
  rw [ENNReal.tsum_add, ENNReal.tsum_add (f := fun x => _ * q x), ← two_mul_excess, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, p.tsum_coe, q.tsum_coe, mul_one, mul_one] at sum
  have s2 := sum.trans (add_le_add_right (mul_le_mul_right h _) _)
  rw [← ofReal_statDist, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by linarith [statDist_nonneg p q]) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at s2
  have e : l / 4 + (R - 1) / (4 * l) = (l / 2 + 1 / (2 * l) + 1 / (2 * l) * R - 1 / l) / 2 := by field_simp; ring
  rw [e]; linarith

/-- The distance is at most `√(R - 1)/2`, where `R` bounds the Rényi sum of order 2. -/
theorem statDist_le_sqrt (p q : PMF β) (hq : ∀ x, q x ≠ 0) {R : ℝ} (hR : 1 ≤ R) (h : renyi 2 p q ≤ .ofReal R) :
    statDist p q ≤ √(R - 1) / 2 := by
  rcases hR.eq_or_lt with rfl | h1
  · refine le_of_forall_pos_le_add fun l hl => ?_
    have := statDist_le_of_renyi_two p q hq zero_le_one h hl
    simp only [sub_self, zero_div, add_zero, sqrt_zero] at this ⊢
    linarith
  · have hl : 0 < √(R - 1) := sqrt_pos.2 (by linarith)
    refine (statDist_le_of_renyi_two p q hq (by linarith) h hl).trans_eq ?_
    have := mul_self_sqrt (show 0 ≤ R - 1 by linarith)
    field_simp; nlinarith

/-- Noise flooding: a Gaussian of width `s` hides an integer shift `t` with `‖t‖² ≤ T` up to `√(exp(T/s²) - 1)/2`. -/
theorem statDist_shift {s T : ℝ} (hs : s ≠ 0) (t : Fin m → ℤ) (ht : ∑ i, (t i : ℝ) ^ 2 ≤ T) :
    statDist ((each m fun _ => gauss s).map (· + t)) (each m fun _ => gauss s) ≤ √(exp (T / s ^ 2) - 1) / 2 := by
  have hT : 0 ≤ T := (sum_nonneg fun i _ => sq_nonneg _).trans ht
  refine statDist_le_sqrt _ _ (fun x => (each_gauss_pos (s := fun _ => s) (fun _ => hs) (fun _ => 0) x).ne')
    (one_le_exp (by positivity)) ((renyi_shift hs one_lt_two t ht).1.trans_eq ?_)
  congr 2; field_simp; ring

/-- A plain form: the distance is at most `‖t‖₂/s`. -/
theorem statDist_shift' {s T : ℝ} (hs : 0 < s) (t : Fin m → ℤ) (ht : ∑ i, (t i : ℝ) ^ 2 ≤ T) :
    statDist ((each m fun _ => gauss s).map (· + t)) (each m fun _ => gauss s) ≤ √T / s := by
  have hT : 0 ≤ T := (sum_nonneg fun i _ => sq_nonneg _).trans ht
  have e : √T / s = √(T / s ^ 2) := by rw [sqrt_div hT, sqrt_sq hs.le]
  rw [e]
  set x := T / s ^ 2
  have hx : 0 ≤ x := by positivity
  rcases le_total x 1 with h | h
  · refine (statDist_shift hs.ne' t ht).trans ?_
    have h2 := abs_le.1 (abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg hx]))
    rw [abs_of_nonneg hx] at h2
    rw [div_le_iff₀ two_pos, ← sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← sqrt_mul hx]
    exact sqrt_le_sqrt (by nlinarith)
  · exact (statDist_le_one _ _).trans (one_le_sqrt.2 h)

end Common.Gauss
