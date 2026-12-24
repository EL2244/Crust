import AllLive.Witness.SharpCells
/-! # The smoothed ratio in closed form, its derivatives, and interpolation on a grid -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory ProbabilityTheory MomentMatching
open MomentMatching.Proof (integral_Rf)
open MomentMatching.Proof.Hermite (hasDerivAt_pdf)
variable {r : Row}

/-- A function with a bounded second derivative stays near its values at the ends of an interval. -/
theorem interpolate {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (f'' x) x) {a b M t : ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |f'' x| ≤ M) (ht : t ∈ Set.Icc a b) : |f t| ≤ max |f a| |f b| + M * (b - a) ^ 2 / 8 := by
  have ab : a ≤ b := ht.1.trans ht.2
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM a ⟨le_rfl, ab⟩)
  have key (σ : ℝ) (hσ : |σ| = 1) : σ * f t ≤ max |f a| |f b| + M * (b - a) ^ 2 / 8 := by
    have d1 (x : ℝ) : HasDerivAt (fun x => σ * f x + M / 2 * ((x - a) * (x - b))) (σ * f' x + M / 2 * (2 * x - a - b)) x :=
      (((h1 x).const_mul σ).add ((((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_id x).sub_const b)).const_mul (M / 2))).congr_deriv
        (by simp only [id]; ring)
    have d2 (x : ℝ) : HasDerivAt (fun x => σ * f' x + M / 2 * (2 * x - a - b)) (σ * f'' x + M) x :=
      (((h2 x).const_mul σ).add (((((hasDerivAt_id x).const_mul 2).sub_const a).sub_const b).const_mul (M / 2))).congr_deriv
        (by ring)
    have cv : ConvexOn ℝ (Set.Icc a b) fun x => σ * f x + M / 2 * ((x - a) * (x - b)) :=
      convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) (fun x _ => (d1 x).continuousAt.continuousWithinAt)
        (fun x _ => (d1 x).hasDerivWithinAt) (fun x _ => (d2 x).hasDerivWithinAt) fun x hx => by
          have := hM x (interior_subset hx)
          have e : |σ * f'' x| ≤ M := by rwa [abs_mul, hσ, one_mul]
          linarith [neg_abs_le (σ * f'' x)]
    have := cv.le_on_segment (Set.left_mem_Icc.2 ab) (Set.right_mem_Icc.2 ab) (by rwa [segment_eq_Icc ab])
    simp only [sub_self, zero_mul, mul_zero, add_zero] at this
    have a1 : σ * f a ≤ |f a| := (le_abs_self _).trans_eq (by rw [abs_mul, hσ, one_mul])
    have b1 : σ * f b ≤ |f b| := (le_abs_self _).trans_eq (by rw [abs_mul, hσ, one_mul])
    have := this.trans (max_le_max a1 b1)
    nlinarith [mul_nonneg M0 (sq_nonneg (2 * t - a - b))]
  rw [abs_le]
  have := key 1 abs_one; have := key (-1) (by simp)
  constructor <;> linarith

/-- The upper tail of the normal distribution. -/
def tailQ (z : ℝ) : ℝ := ∫ θ, stepAt z θ ∂γ1
theorem integrable_pdf0 : Integrable pdf0 := integrable_gaussianPDFReal 0 1
theorem continuous_pdf0 : Continuous pdf0 := continuous_iff_continuousAt.2 fun x => (hasDerivAt_pdf x).continuousAt
theorem tailQ_eq (z : ℝ) : tailQ z = (∫ θ in Set.Ioi 0, pdf0 θ) - ∫ θ in (0 : ℝ)..z, pdf0 θ := by
  have e : tailQ z = ∫ θ in Set.Ioi z, pdf0 θ := by
    have := integral_step z fun _ => 1
    simp only [mul_one] at this; exact this
  have a := intervalIntegral.integral_Iic_add_Ioi (b := z) integrable_pdf0.integrableOn integrable_pdf0.integrableOn
  have b := intervalIntegral.integral_Iic_add_Ioi (b := 0) integrable_pdf0.integrableOn integrable_pdf0.integrableOn
  have c := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := z) integrable_pdf0.integrableOn integrable_pdf0.integrableOn
  rw [e]; linarith
theorem hasDerivAt_tailQ (z : ℝ) : HasDerivAt tailQ (-pdf0 z) z := by
  rw [funext tailQ_eq]
  exact (intervalIntegral.integral_hasDerivAt_right (continuous_pdf0.intervalIntegrable _ _)
    (continuous_pdf0.stronglyMeasurableAtFilter _ _) continuous_pdf0.continuousAt).const_sub _
theorem smoothM_eq {s : ℝ} (hs : 0 < s) (u : ℝ) :
    smoothM r s u = entry r 0 + ∑ j ∈ range (20 * r.m + 1), jump r j * tailQ ((edge r j - u) / s) := by
  have e (j : ℕ) (ξ : ℝ) : stepAt (edge r j) (u + s * ξ) = stepAt ((edge r j - u) / s) ξ := by
    unfold stepAt; congr 1; rw [div_le_iff₀ hs, sub_le_iff_le_add', mul_comm]
  have i (j : ℕ) : Integrable (fun ξ => jump r j * stepAt ((edge r j - u) / s) ξ) γ1 := by
    simpa using (integrable_step ((edge r j - u) / s) (integrable_const (1 : ℝ))).const_mul (jump r j)
  simp only [smoothM, W_sum, e]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => i j), integral_finsetSum _ fun j _ => i j]
  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl
/-- The first and second derivatives of the smoothed rule. -/
def smoothD (r : Row) (s u : ℝ) : ℝ := ∑ j ∈ range (20 * r.m + 1), jump r j * (pdf0 ((edge r j - u) / s) / s)
def smoothDD (r : Row) (s u : ℝ) : ℝ :=
  ∑ j ∈ range (20 * r.m + 1), jump r j * ((edge r j - u) / s * pdf0 ((edge r j - u) / s) / s ^ 2)
theorem hasDerivAt_arg (e s u : ℝ) : HasDerivAt (fun u => (e - u) / s) (-1 / s) u :=
  ((hasDerivAt_id u).const_sub e).div_const s
theorem hasDerivAt_smoothM {s : ℝ} (hs : 0 < s) (u : ℝ) : HasDerivAt (smoothM r s) (smoothD r s u) u := by
  rw [funext (smoothM_eq hs)]
  refine (HasDerivAt.fun_sum fun j _ => ?_).const_add _
  exact (((hasDerivAt_tailQ _).comp u (hasDerivAt_arg _ s u)).const_mul _).congr_deriv (by ring)
theorem hasDerivAt_smoothD (s u : ℝ) : HasDerivAt (smoothD r s) (smoothDD r s u) u := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  exact ((((hasDerivAt_pdf _).comp u (hasDerivAt_arg _ s u)).div_const s).const_mul _).congr_deriv (by simp only [pdf0]; ring)
/-- The total variation of the table. -/
def variation (r : Row) : ℝ := ∑ j ∈ range (20 * r.m + 1), |jump r j|
theorem pdf0_le (z : ℝ) : 0 ≤ pdf0 z ∧ pdf0 z ≤ 0.4 :=
  ⟨gaussianPDFReal_nonneg .., (pdf_le z).trans (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg z])))⟩
theorem mul_pdf0_le (z : ℝ) : |z * pdf0 z| ≤ 0.243 := by
  have a : |z| ≤ Real.exp ((z ^ 2 - 1) / 2) := by
    have := Real.add_one_le_exp ((z ^ 2 - 1) / 2); nlinarith [sq_nonneg (|z| - 1), sq_abs z]
  have b : Real.exp (-1 / 2) ≤ 0.6066 := by
    have := Real.exp_bound (x := -1 / 2) (by norm_num [abs_of_neg]) (n := 8) (by norm_num)
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at this
    have := (abs_le.1 this).2
    norm_num [abs_of_neg] at this ⊢; linarith
  rw [abs_mul, abs_of_nonneg (pdf0_le z).1]
  calc |z| * pdf0 z ≤ Real.exp ((z ^ 2 - 1) / 2) * (0.4 * Real.exp (-z ^ 2 / 2)) :=
        mul_le_mul a (pdf_le z) (pdf0_le z).1 (Real.exp_pos _).le
    _ = 0.4 * Real.exp (-1 / 2) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by linarith
theorem smoothD_le {s : ℝ} (hs : 0 < s) (u : ℝ) : |smoothD r s u| ≤ variation r * (0.4 / s) := by
  rw [variation, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_div, abs_of_pos hs, abs_of_nonneg (pdf0_le _).1]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pdf0_le _).2 hs.le) (abs_nonneg _)
theorem smoothDD_le (s u : ℝ) : |smoothDD r s u| ≤ variation r * (0.243 / s ^ 2) := by
  rw [variation, sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg s)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_pdf0_le _) (sq_nonneg s)) (abs_nonneg _)
theorem smoothM_mem (s u : ℝ) : 0 ≤ smoothM r s u ∧ smoothM r s u ≤ 1 :=
  ⟨integral_nonneg fun _ => (W_mem _).1, (integral_mono (integrable_W s u) (integrable_const 1) fun _ => (W_mem _).2).trans (by simp)⟩

/-- The smoothed deviation as a function of the centre of the rule's argument. -/
def smoothF (r : Row) (s c u : ℝ) : ℝ := Real.exp (r.B * u + c) / r.p * smoothM r s u - 1
theorem smooth_closed (x s : ℝ) : ∫ ξ, Rf r.B r.p r.W (x + s * ξ) ∂γ1 =
    smoothF r s (r.B ^ 2 * (1 - s ^ 2) / 2) (x - r.B * (1 - s ^ 2)) + 1 := by
  have e (ξ : ℝ) : Rf r.B r.p r.W (x + s * ξ) = Real.exp (r.B * (x - r.B * (1 - s ^ 2)) + r.B ^ 2 * (1 - s ^ 2) / 2) / r.p *
      Rf (r.B * s) 1 (fun v => r.W (x - r.B * (1 - s ^ 2) + s * v)) ξ := by
    simp only [Rf, div_one]
    rw [show x - r.B * (1 - s ^ 2) + s * (ξ - r.B * s) = x + s * ξ - r.B by ring, div_mul_eq_mul_div, mul_left_comm, ← Real.exp_add]
    congr 3; ring
  simp only [e]
  rw [integral_const_mul, integral_Rf, div_one, smoothF, sub_add_cancel]; rfl
/-- Between two points of the grid, where the exponential factor is at most `G`. -/
theorem smoothF_between {s c a b G M t : ℝ} (hs : 0 < s) (p0 : 0 < r.p) (hG : Real.exp (r.B * b + c) / r.p ≤ G)
    (hM : G * (r.B ^ 2 + 2 * r.B * (variation r * (0.4 / s)) + variation r * (0.243 / s ^ 2)) ≤ M) (ht : t ∈ Set.Icc a b) :
    |smoothF r s c t| ≤ max |smoothF r s c a| |smoothF r s c b| + M * (b - a) ^ 2 / 8 := by
  have B0 := B_nonneg r
  have g (u : ℝ) : HasDerivAt (fun u => Real.exp (r.B * u + c) / r.p) (r.B * (Real.exp (r.B * u + c) / r.p)) u :=
    ((((hasDerivAt_id u).const_mul r.B).add_const c).exp.div_const r.p).congr_deriv (by simp only [id]; ring)
  refine interpolate (f' := fun u => Real.exp (r.B * u + c) / r.p * (r.B * smoothM r s u + smoothD r s u))
    (f'' := fun u => Real.exp (r.B * u + c) / r.p * (r.B ^ 2 * smoothM r s u + 2 * r.B * smoothD r s u + smoothDD r s u))
    (fun u => (((g u).mul (hasDerivAt_smoothM hs u)).sub_const 1).congr_deriv (by ring))
    (fun u => ((g u).mul (((hasDerivAt_smoothM hs u).const_mul r.B).add (hasDerivAt_smoothD s u))).congr_deriv
      (by simp only [Pi.add_apply]; ring)) (fun u hu => le_trans ?_ hM) ht
  have g0 : 0 ≤ Real.exp (r.B * u + c) / r.p := by positivity
  have g1 : Real.exp (r.B * u + c) / r.p ≤ G :=
    (div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [hu.2])) p0.le).trans hG
  rw [abs_mul, abs_of_nonneg g0]
  refine mul_le_mul g1 ?_ (abs_nonneg _) (g0.trans g1)
  have m := smoothM_mem (r := r) s u
  have d := abs_le.1 (smoothD_le (r := r) hs u)
  have dd := abs_le.1 (smoothDD_le (r := r) s u)
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg B0 B0, mul_le_mul_of_nonneg_left d.1 B0, mul_le_mul_of_nonneg_left d.2 B0]
end AllLive.Witness
