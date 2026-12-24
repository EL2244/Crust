import AllLive.Witness.SharpTailsForm
/-! # Interpolation from second differences, and four derivatives of the smoothed ratio -/
noncomputable section
namespace RoomLocal.Tables.Proof
open Finset Real
open AllLive (Row)
open AllLive.Witness
open MomentMatching.Proof.Hermite (hasDerivAt_pdf)

/-- A function whose second derivative is at least `-M` passes its chord by at most `M h²/8`. -/
theorem chord_le {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x) (h2 : ∀ x, HasDerivAt f' (f'' x) x) {a h M τ : ℝ} (h0 : 0 ≤ h)
    (M0 : 0 ≤ M) (hM : ∀ x ∈ Set.Icc a (a + h), -M ≤ f'' x) (t0 : 0 ≤ τ) (t1 : τ ≤ 1) :
    f (a + τ * h) ≤ (1 - τ) * f a + τ * f (a + h) + M * h ^ 2 / 8 := by
  have d1 (x : ℝ) : HasDerivAt (fun x => f x + M / 2 * ((x - a) * (x - (a + h)))) (f' x + M / 2 * (2 * x - a - (a + h))) x :=
    ((h1 x).add ((((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_id x).sub_const (a + h))).const_mul (M / 2))).congr_deriv
      (by simp only [id]; ring)
  have d2 (x : ℝ) : HasDerivAt (fun x => f' x + M / 2 * (2 * x - a - (a + h))) (f'' x + M) x :=
    ((h2 x).add (((((hasDerivAt_id x).const_mul 2).sub_const a).sub_const (a + h)).const_mul (M / 2))).congr_deriv (by ring)
  have cv : ConvexOn ℝ (Set.Icc a (a + h)) fun x => f x + M / 2 * ((x - a) * (x - (a + h))) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (fun x _ => (d1 x).continuousAt.continuousWithinAt)
      (fun x _ => (d1 x).hasDerivWithinAt) (fun x _ => (d2 x).hasDerivWithinAt) fun x hx => by linarith [hM x (interior_subset hx)]
  have ab : a ≤ a + h := by linarith
  have := cv.2 (Set.left_mem_Icc.2 ab) (Set.right_mem_Icc.2 ab) (sub_nonneg.2 t1) t0 (by ring)
  simp only [smul_eq_mul, sub_self, zero_mul, mul_zero, add_zero] at this
  rw [show (1 - τ) * a + τ * (a + h) = a + τ * h by ring] at this
  nlinarith [mul_nonneg (mul_nonneg M0 (sq_nonneg h)) (sq_nonneg (2 * τ - 1))]
theorem nonneg_of_deriv {k k' : ℝ → ℝ} (hd : ∀ x, HasDerivAt k (k' x) x) (z : k 0 = 0) {h : ℝ} (hk : ∀ x ∈ Set.Icc 0 h, 0 ≤ k' x) :
    ∀ x ∈ Set.Icc 0 h, 0 ≤ k x := fun x hx => by
  have m : MonotoneOn k (Set.Icc 0 h) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt) fun x hx => hk x (interior_subset hx)
  exact z ▸ m ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
/-- A function with four derivatives. -/
structure Four (f f1 f2 f3 f4 : ℝ → ℝ) : Prop where
  (d0 : ∀ x, HasDerivAt f (f1 x) x) (d1 : ∀ x, HasDerivAt f1 (f2 x) x) (d2 : ∀ x, HasDerivAt f2 (f3 x) x) (d3 : ∀ x, HasDerivAt f3 (f4 x) x)
variable {f f1 f2 f3 f4 : ℝ → ℝ}
theorem Four.neg (F : Four f f1 f2 f3 f4) : Four (fun x => -f x) (fun x => -f1 x) (fun x => -f2 x) (fun x => -f3 x) fun x => -f4 x :=
  ⟨fun x => (F.d0 x).neg, fun x => (F.d1 x).neg, fun x => (F.d2 x).neg, fun x => (F.d3 x).neg⟩
theorem Four.const_mul (F : Four f f1 f2 f3 f4) (c : ℝ) :
    Four (fun x => c * f x) (fun x => c * f1 x) (fun x => c * f2 x) (fun x => c * f3 x) fun x => c * f4 x :=
  ⟨fun x => (F.d0 x).const_mul c, fun x => (F.d1 x).const_mul c, fun x => (F.d2 x).const_mul c, fun x => (F.d3 x).const_mul c⟩
theorem Four.second (F : Four f f1 f2 f3 f4) {a h M : ℝ} (h0 : 0 ≤ h) (M0 : 0 ≤ M) (hM : ∀ x ∈ Set.Icc (a - h) (a + h), f4 x ≤ M) :
    f (a + h) - 2 * f a + f (a - h) ≤ h ^ 2 * f2 a + M * h ^ 4 / 12 := by
  have up (g g' : ℝ → ℝ) (d : ∀ x, HasDerivAt g (g' x) x) (τ : ℝ) : HasDerivAt (fun τ => g (a + τ)) (g' (a + τ)) τ := (d _).comp_const_add a τ
  have dn (g g' : ℝ → ℝ) (d : ∀ x, HasDerivAt g (g' x) x) (τ : ℝ) : HasDerivAt (fun τ => g (a - τ)) (-g' (a - τ)) τ := (d _).comp_const_sub a τ
  have k2 : ∀ τ ∈ Set.Icc 0 h, 0 ≤ M * τ ^ 2 + 2 * f2 a - (f2 (a + τ) + f2 (a - τ)) := fun τ hτ => by
    have := chord_le F.neg.d2 F.neg.d3 (a := a - τ) (h := 2 * τ) (τ := 1 / 2) (by linarith [hτ.1]) M0
      (fun x hx => neg_le_neg (hM x ⟨by linarith [hx.1, hτ.2], by linarith [hx.2, hτ.2]⟩)) (by norm_num) (by norm_num)
    rw [show a - τ + 1 / 2 * (2 * τ) = a by ring, show a - τ + 2 * τ = a + τ by ring] at this
    linarith
  have k1 := nonneg_of_deriv (k := fun τ => M * τ ^ 3 / 3 + 2 * τ * f2 a - (f1 (a + τ) - f1 (a - τ))) (fun τ =>
    ((((((hasDerivAt_id τ).pow 3).const_mul M).div_const 3).add (((hasDerivAt_id τ).const_mul 2).mul_const _)).sub
      ((up _ _ F.d1 τ).sub (dn _ _ F.d1 τ))).congr_deriv (by simp only [id]; push_cast; ring)) (by simp) k2
  have k0 := nonneg_of_deriv (k := fun τ => M * τ ^ 4 / 12 + τ ^ 2 * f2 a - (f (a + τ) + f (a - τ) - 2 * f a)) (fun τ =>
    ((((((hasDerivAt_id τ).pow 4).const_mul M).div_const 12).add (((hasDerivAt_id τ).pow 2).mul_const _)).sub
      (((up _ _ F.d0 τ).add (dn _ _ F.d0 τ)).sub_const _)).congr_deriv (by simp only [id]; push_cast; ring)) (by simp; ring) k1 h ⟨h0, le_rfl⟩
  linarith
/-- Between two points of a grid, from the second differences at both and a bound on the fourth derivative. -/
theorem Four.between (F : Four f f1 f2 f3 f4) {a h E U τ : ℝ} (h0 : 0 < h) (E0 : 0 ≤ E) (U0 : 0 ≤ U)
    (hE : ∀ x ∈ Set.Icc (a - h) (a + 2 * h), f4 x * (h ^ 4 * (5 / 24)) ≤ E) (u1 : 2 * f a + E - (f (a - h) + f (a + h)) ≤ U)
    (u2 : 2 * f (a + h) + E - (f a + f (a + 2 * h)) ≤ U) (t0 : 0 ≤ τ) (t1 : τ ≤ 1) :
    f (a + τ * h) ≤ (1 - τ) * f a + τ * f (a + h) + U / 8 := by
  have c0 : 0 < h ^ 4 * (5 / 24) := by positivity
  obtain ⟨M, rfl⟩ : ∃ M, E = M * (h ^ 4 * (5 / 24)) := ⟨E / _, (div_mul_cancel₀ _ c0.ne').symm⟩
  have M0 : 0 ≤ M := nonneg_of_mul_nonneg_left E0 c0
  have hM (x : ℝ) (hx : x ∈ Set.Icc (a - h) (a + 2 * h)) : f4 x ≤ M := le_of_mul_le_mul_right (hE x hx) c0
  have s1 := F.second (a := a) h0.le M0 fun x hx => hM x ⟨hx.1, by linarith [hx.2]⟩
  have s2 := F.second (a := a + h) h0.le M0 fun x hx => hM x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [show a + h + h = a + 2 * h by ring, add_sub_cancel_right] at s2
  have h2 : 0 < h ^ 2 := by positivity
  have := chord_le F.d0 F.d1 (a := a) (M := U / h ^ 2) h0.le (by positivity) (fun x hx => by
    have x0 : 0 ≤ (x - a) / h := div_nonneg (by linarith [hx.1]) h0.le
    have x1 : (x - a) / h ≤ 1 := (div_le_one h0).2 (by linarith [hx.2])
    have := chord_le F.neg.d2 F.neg.d3 (a := a) h0.le M0
      (fun y hy => neg_le_neg (hM y ⟨by linarith [hy.1], by linarith [hy.2]⟩)) x0 x1
    rw [div_mul_cancel₀ _ h0.ne', add_sub_cancel] at this
    generalize (x - a) / h = σ at *
    rw [neg_le, le_div_iff₀ h2]
    have a1 := mul_le_mul_of_nonneg_left (show -(h ^ 2 * f2 a) + M * h ^ 4 / 8 ≤ U by linarith) (sub_nonneg.2 x1)
    have a2 := mul_le_mul_of_nonneg_left (show -(h ^ 2 * f2 (a + h)) + M * h ^ 4 / 8 ≤ U by linarith) x0
    nlinarith [mul_le_mul_of_nonneg_right this h2.le]) t0 t1
  rwa [div_mul_cancel₀ _ h2.ne'] at this

/-! ## The smoothed ratio -/
variable {r : Row}
def smooth3 (r : Row) (s u : ℝ) : ℝ :=
  ∑ j ∈ range (20 * r.m + 1), jump r j * ((((edge r j - u) / s) ^ 2 - 1) * pdf0 ((edge r j - u) / s) / s ^ 3)
def smooth4 (r : Row) (s u : ℝ) : ℝ :=
  ∑ j ∈ range (20 * r.m + 1), jump r j * ((((edge r j - u) / s) ^ 3 - 3 * ((edge r j - u) / s)) * pdf0 ((edge r j - u) / s) / s ^ 4)
theorem four_smooth {s : ℝ} (hs : 0 < s) : Four (smoothM r s) (smoothD r s) (smoothDD r s) (smooth3 r s) (smooth4 r s) := by
  refine ⟨hasDerivAt_smoothM hs, hasDerivAt_smoothD s, fun u => HasDerivAt.fun_sum fun j _ => ?_, fun u => HasDerivAt.fun_sum fun j _ => ?_⟩
  · exact ((((hasDerivAt_arg _ s u).mul ((hasDerivAt_pdf _).comp u (hasDerivAt_arg _ s u))).div_const _).const_mul _).congr_deriv
      (by simp only [pdf0, Function.comp]; ring)
  · exact ((((((hasDerivAt_arg _ s u).pow 2).sub_const 1).mul ((hasDerivAt_pdf _).comp u (hasDerivAt_arg _ s u))).div_const _).const_mul _).congr_deriv
      (by simp only [pdf0, Function.comp, Pi.pow_apply]; push_cast; ring)
theorem poly_pdf_le {P c z : ℝ} (c0 : 0 ≤ c) (h : P ^ 2 ≤ c ^ 2 * exp (z ^ 2)) : |P * pdf0 z| ≤ 0.4 * c := by
  have a : |P| ≤ c * exp (z ^ 2 / 2) := abs_le_of_sq_le_sq' (by rwa [mul_pow, ← exp_nat_mul, show ((2 : ℕ) : ℝ) * (z ^ 2 / 2) = z ^ 2 by push_cast; ring])
    (by positivity) |> abs_le.2
  rw [abs_mul, abs_of_nonneg (pdf0_le z).1]
  calc |P| * pdf0 z ≤ c * exp (z ^ 2 / 2) * (0.4 * exp (-z ^ 2 / 2)) := mul_le_mul a (pdf_le z) (pdf0_le z).1 (by positivity)
    _ = 0.4 * c := by rw [mul_mul_mul_comm, ← exp_add, show z ^ 2 / 2 + -z ^ 2 / 2 = 0 by ring, exp_zero]; ring
theorem exp_five (w : ℝ) (w0 : 0 ≤ w) : 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24 ≤ exp w := by
  have := sum_le_exp_of_nonneg w0 5
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at this
  norm_num at this ⊢; linarith
theorem two_pdf_le (z : ℝ) : |(z ^ 2 - 1) * pdf0 z| ≤ 0.4 := by
  refine (poly_pdf_le zero_le_one ?_).trans_eq (mul_one _)
  have := exp_five _ (sq_nonneg z)
  have w0 := sq_nonneg z
  generalize z ^ 2 = w at *
  nlinarith [sq_nonneg (w - 3), mul_nonneg w0 (sq_nonneg (w - 2)), mul_nonneg w0 w0, sq_nonneg (w ^ 2)]
theorem three_pdf_le (z : ℝ) : |(z ^ 3 - 3 * z) * pdf0 z| ≤ 0.6 := by
  refine (poly_pdf_le (c := 1.5) (by norm_num) ?_).trans_eq (by norm_num)
  have := exp_five _ (sq_nonneg z)
  rw [show (z ^ 3 - 3 * z) ^ 2 = z ^ 2 * (z ^ 2 - 3) ^ 2 by ring]
  have w0 := sq_nonneg z
  generalize z ^ 2 = w at *
  nlinarith [sq_nonneg (w - 1 / 2), sq_nonneg (w ^ 2 - 4 * w), sq_nonneg w]
theorem sum_jump_le {t : ℕ → ℝ} {c : ℝ} (h : ∀ j, |t j| ≤ c) : |∑ j ∈ range (20 * r.m + 1), jump r j * t j| ≤ variation r * c := by
  rw [variation, sum_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))
/-- The factor `e^(B u + c)/p` and the fourth derivative of the ratio. -/
def tilt (r : Row) (c u : ℝ) : ℝ := exp (r.B * u + c) / r.p
def ratio4 (r : Row) (s c u : ℝ) : ℝ := tilt r c u *
  (r.B ^ 4 * smoothM r s u + 4 * r.B ^ 3 * smoothD r s u + 6 * r.B ^ 2 * smoothDD r s u + 4 * r.B * smooth3 r s u + smooth4 r s u)
theorem four_ratio {s : ℝ} (hs : 0 < s) (c : ℝ) : ∃ f1 f2 f3, Four (fun u => tilt r c u * smoothM r s u) f1 f2 f3 (ratio4 r s c) := by
  have g (u : ℝ) : HasDerivAt (tilt r c) (r.B * tilt r c u) u :=
    ((((hasDerivAt_id u).const_mul r.B).add_const c).exp.div_const r.p).congr_deriv (by simp only [id, tilt]; ring)
  obtain ⟨d0, d1, d2, d3⟩ := four_smooth (r := r) hs
  refine ⟨fun u => tilt r c u * (r.B * smoothM r s u + smoothD r s u),
    fun u => tilt r c u * (r.B ^ 2 * smoothM r s u + 2 * r.B * smoothD r s u + smoothDD r s u),
    fun u => tilt r c u * (r.B ^ 3 * smoothM r s u + 3 * r.B ^ 2 * smoothD r s u + 3 * r.B * smoothDD r s u + smooth3 r s u),
    fun u => ((g u).mul (d0 u)).congr_deriv (by ring),
    fun u => ((g u).mul (((d0 u).const_mul _).add (d1 u))).congr_deriv (by simp only [Pi.add_apply]; ring),
    fun u => ((g u).mul ((((d0 u).const_mul _).add ((d1 u).const_mul _)).add (d2 u))).congr_deriv (by simp only [Pi.add_apply]; ring),
    fun u => ((g u).mul (((((d0 u).const_mul _).add ((d1 u).const_mul _)).add ((d2 u).const_mul _)).add (d3 u))).congr_deriv
      (by simp only [Pi.add_apply, ratio4]; ring)⟩
theorem ratio4_le {s c u : ℝ} (s0 : 0 < s) (s1 : s ≤ 1) (p0 : 0 < r.p) (B1 : r.B ≤ 0.05) :
    |ratio4 r s c u| ≤ tilt r c u * (1 / 10 ^ 5 + 0.7 * variation r / s ^ 4) := by
  have B0 := B_nonneg r
  have g0 : 0 ≤ tilt r c u := by unfold tilt; positivity
  have V0 : 0 ≤ variation r := sum_nonneg fun _ _ => abs_nonneg _
  rw [ratio4, abs_mul, abs_of_nonneg g0]
  refine mul_le_mul_of_nonneg_left ?_ g0
  have w (k : ℕ) (hk : k ≤ 4) (x : ℝ) (x0 : 0 ≤ x) : variation r * (x / s ^ k) ≤ x * (variation r / s ^ 4) := by
    rw [mul_div_left_comm]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left V0 (by positivity) (pow_le_pow_of_le_one s0.le s1 hk)) x0
  have m0 := smoothM_mem (r := r) s u
  have m1 := (smoothD_le (r := r) s0 u).trans (by simpa using w 1 (by norm_num) 0.4 (by norm_num))
  have m2 := (smoothDD_le (r := r) s u).trans (w 2 (by norm_num) 0.243 (by norm_num))
  have m3 : |smooth3 r s u| ≤ 0.4 * (variation r / s ^ 4) := (sum_jump_le fun j => by
    rw [abs_div, abs_of_pos (pow_pos s0 3)]; exact div_le_div_of_nonneg_right (two_pdf_le _) (by positivity)).trans (w 3 (by norm_num) 0.4 (by norm_num))
  have m4 : |smooth4 r s u| ≤ 0.6 * (variation r / s ^ 4) := (sum_jump_le fun j => by
    rw [abs_div, abs_of_pos (pow_pos s0 4)]; exact div_le_div_of_nonneg_right (three_pdf_le _) (by positivity)).trans (w 4 le_rfl 0.6 (by norm_num))
  have v0 : 0 ≤ variation r / s ^ 4 := by positivity
  rw [mul_div_assoc]
  generalize variation r / s ^ 4 = v at *
  have b2 : r.B ^ 2 ≤ 0.05 ^ 2 := pow_le_pow_left₀ B0 B1 2
  have b3 : r.B ^ 3 ≤ 0.05 ^ 3 := pow_le_pow_left₀ B0 B1 3
  have b4 : r.B ^ 4 ≤ 0.05 ^ 4 := pow_le_pow_left₀ B0 B1 4
  have t (x y c d : ℝ) (x0 : 0 ≤ x) (hx : x ≤ c) (hy : |y| ≤ d) : |x * y| ≤ c * d := by
    rw [abs_mul, abs_of_nonneg x0]; exact mul_le_mul hx hy (abs_nonneg _) (x0.trans hx)
  have t0 := abs_le.1 (t _ _ _ 1 (by positivity) b4 (abs_le.2 ⟨by linarith [m0.1], m0.2⟩))
  have t1 := abs_le.1 (t _ _ _ _ (by positivity) b3 m1)
  have t2 := abs_le.1 (t _ _ _ _ (by positivity) b2 m2)
  have t3 := abs_le.1 (t _ _ _ _ B0 B1 m3)
  have t4 := abs_le.1 m4
  rw [abs_le]; constructor <;> linarith
end RoomLocal.Tables.Proof
