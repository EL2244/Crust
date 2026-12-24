import Common.Tools.GaussVec
import Common.Tools.Ratio
/-! # Sums of discrete Gaussians

The sum of independent discrete Gaussians is within a ratio `(1 + δ)/(1 - δ)` of one discrete Gaussian whose variance is
the sum of the variances, if the conditional width lies above the smoothing width (Micciancio and Peikert, Crypto 2013). -/
noncomputable section
open Real Finset
open scoped ENNReal
namespace Common.Gauss
variable {m : ℕ} {β : Type}

/-- If the ratio of two distributions is a constant times a value in `[lo, hi]`, then it lies within `hi/lo` of 1. -/
theorem ratioLe_of_band {p g : PMF β} {K lo hi : ℝ} {t : β → ℝ} (hK : 0 < K) (hlo : 0 < lo) (ht : ∀ z, lo ≤ t z ∧ t z ≤ hi)
    (h : ∀ z, p z = .ofReal (K * t z) * g z) : RatioLe (.ofReal (hi / lo)) p g ∧ RatioLe (.ofReal (hi / lo)) g p := by
  have up : ∀ z, p z ≤ .ofReal (K * hi) * g z := fun z => by rw [h]; gcongr; exact (ht z).2
  have dn : ∀ z, .ofReal (K * lo) * g z ≤ p z := fun z => by rw [h]; gcongr; exact (ht z).1
  have s1 := ENNReal.tsum_le_tsum up
  have s2 := ENNReal.tsum_le_tsum dn
  rw [ENNReal.tsum_mul_left, p.tsum_coe, g.tsum_coe, mul_one] at s1 s2
  have k1 : 1 ≤ K * hi := ENNReal.one_le_ofReal.1 s1
  have k2 : K * lo ≤ 1 := ENNReal.ofReal_le_one.1 s2
  have hhi : 0 < hi := by by_contra hn; nlinarith [not_lt.1 hn]
  refine ⟨fun z => (up z).trans ?_, fun z => le_trans ?_ (mul_le_mul_right (dn z) _)⟩
  · gcongr; rw [le_div_iff₀ hlo]; nlinarith
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
    rwa [show hi / lo * (K * lo) = K * hi by field_simp]

theorem conv_apply [AddGroup β] (p p' : PMF β) (z : β) : conv p p' z = ∑' y, p (z - y) * p' y := by
  rw [← mean_ind_eq, conv]
  simp only [mean_bind', mean_pure']
  rw [mean_comm]
  refine tsum_congr fun y => ?_
  rw [mul_comm, ← mean_ind_eq p]
  exact congrArg (· * _) (congrArg _ (funext fun x => ind_congr eq_sub_iff_add_eq.symm))

/-- The mass of `x + k y` for Gaussian `x` and `y`, where `c² = a² + k² b²` and `w c = a b`. -/
theorem conv_gauss_apply {a b c w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k : ℤ) (h2 : c ^ 2 = a ^ 2 + k ^ 2 * b ^ 2)
    (hw : w * c = a * b) (u v : ℝ) (z : ℤ) :
    conv (gauss a u) ((gauss b v).map (k * ·)) z =
      .ofReal (theta c (u + k * v) / (theta a u * theta b v) * theta w (v + k * b ^ 2 * (z - u - k * v) / c ^ 2)) *
        gauss c (u + k * v) z := by
  have hw' : w = a * b / c := by rw [← hw]; field_simp
  have hw0 : 0 < w := by rw [hw']; positivity
  have ta := theta_pos ha u
  have tb := theta_pos hb v
  have tc := theta_pos hc (u + k * v)
  have e0 : conv (gauss a u) ((gauss b v).map (k * ·)) z = ∑' y : ℤ, gauss a u (z - k * y) * gauss b v y := by
    rw [conv_apply]
    have := mean_map (gauss b v) (k * ·) fun y => gauss a u (z - y)
    simp only [mean, mul_comm] at this ⊢
    exact this
  have e : ∀ y : ℤ, gauss a u (z - k * y) * gauss b v y = .ofReal (rho c (z - (u + k * v)) / (theta a u * theta b v) *
      rho w (y - (v + k * b ^ 2 * (z - u - k * v) / c ^ 2))) := fun y => by
    rw [gauss_apply ha.ne', gauss_apply hb.ne', ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) ta).le, div_mul_div_comm,
      div_mul_eq_mul_div, rho, rho, rho, rho, ← exp_add, ← exp_add]
    congr 3
    have h3 : a ^ 2 + k ^ 2 * b ^ 2 ≠ 0 := by rw [← h2]; positivity
    rw [hw', div_pow, h2]; push_cast; field_simp; ring
  rw [e0]
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (div_pos (rho_pos _ _) (mul_pos ta tb)).le (rho_pos _ _).le)
    ((summable_rho hw0 _).mul_left _), tsum_mul_left, gauss_apply hc.ne',
    ← ENNReal.ofReal_mul (mul_pos (by positivity) (theta_pos hw0 _)).le]
  congr 1
  change _ * theta w _ = _
  field_simp

/-- **Convolution.** `x + k y` is within `(1 + δ(α))/(1 - δ(α))` of a Gaussian of width `c = √(a² + k² b²)`, both ways, if
`a b/c ≥ α ≥ 1`. -/
theorem conv_gauss_scaled {a b c α : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k : ℤ) (h2 : c ^ 2 = a ^ 2 + k ^ 2 * b ^ 2)
    (hα : 1 ≤ α) (hw : α * c ≤ a * b) (u v : ℝ) :
    let r := ENNReal.ofReal ((1 + delta α) / (1 - delta α))
    RatioLe r (conv (gauss a u) ((gauss b v).map (k * ·))) (gauss c (u + k * v)) ∧
      RatioLe r (gauss c (u + k * v)) (conv (gauss a u) ((gauss b v).map (k * ·))) := by
  intro r
  have hw' : α ≤ a * b / c := (le_div_iff₀ hc).2 hw
  have hw0 : 0 < a * b / c := by positivity
  have hq : 0 < 1 - delta α := by linarith [delta_lt_one hα]
  have := ratioLe_of_band (K := theta c (u + k * v) / (theta a u * theta b v))
    (div_pos (theta_pos hc _) (mul_pos (theta_pos ha _) (theta_pos hb _))) (by positivity)
    (fun z : ℤ => theta_mem (by linarith) hw' (v + k * b ^ 2 * (z - u - k * v) / c ^ 2))
    (conv_gauss_apply ha hb hc k h2 (by field_simp) u v)
  rwa [mul_div_mul_left _ _ (by positivity)] at this

/-- The sum of two Gaussians. -/
theorem conv_gauss {a b c α : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h2 : c ^ 2 = a ^ 2 + b ^ 2)
    (hα : 1 ≤ α) (hw : α * c ≤ a * b) (u v : ℝ) :
    let r := ENNReal.ofReal ((1 + delta α) / (1 - delta α))
    RatioLe r (conv (gauss a u) (gauss b v)) (gauss c (u + v)) ∧ RatioLe r (gauss c (u + v)) (conv (gauss a u) (gauss b v)) := by
  have := conv_gauss_scaled ha hb hc 1 (by simpa using h2) hα hw u v
  simpa only [one_mul, Int.cast_one, show (fun x : ℤ => x) = id from rfl, PMF.map_id] using this

/-- The sum of the coordinates of independent draws, one step at a time. -/
theorem sum_each_succ [AddCommMonoid β] (p : Fin (m + 1) → PMF β) :
    (each (m + 1) p).map (fun x => ∑ i, x i) = conv (p 0) ((each m fun i => p i.succ).map fun x => ∑ i, x i) :=
  ext_mean fun g => by simp only [conv, each, mean_map, mean_bind', mean_pure', Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- The sum of `N + 1` Gaussians of width `s ≥ √2 α` is within `((1 + δ)/(1 - δ))^N` of a Gaussian of width `s √(N + 1)`. -/
theorem sum_gauss {s α : ℝ} (hα : 1 ≤ α) (hs : 2 * α ^ 2 ≤ s ^ 2) (hs0 : 0 < s) : ∀ (N : ℕ) (u : Fin (N + 1) → ℝ),
    let r := ENNReal.ofReal ((1 + delta α) / (1 - delta α))
    let p := (each (N + 1) fun i => gauss s (u i)).map fun x => ∑ i, x i
    RatioLe (r ^ N) p (gauss (s * √(N + 1)) (∑ i, u i)) ∧ RatioLe (r ^ N) (gauss (s * √(N + 1)) (∑ i, u i)) p
  | 0, u => by
    intro r p
    have : p = gauss s (u 0) := ext_mean fun g => by simp [p, each]
    simp [this, RatioLe.refl]
  | N + 1, u => by
    intro r p
    have ih := sum_gauss hα hs hs0 N fun i => u i.succ
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have q1 := sq_sqrt (show (0 : ℝ) ≤ N + 1 by linarith)
    have q2 := sq_sqrt (show (0 : ℝ) ≤ (N + 1 : ℕ) + 1 by positivity)
    have step := conv_gauss (a := s) (b := s * √(N + 1)) (c := s * √((N + 1 : ℕ) + 1)) hs0 (by positivity) (by positivity)
      (by rw [mul_pow, mul_pow, q1, q2]; push_cast; ring) hα
      (by
        refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
        rw [mul_pow, mul_pow, mul_pow, mul_pow, q1, q2]; push_cast
        have : α ^ 2 * (N + 1 + 1) ≤ s ^ 2 * (N + 1) := by nlinarith [sq_nonneg α]
        nlinarith [sq_nonneg s]) (u 0) (∑ i : Fin (N + 1), u i.succ)
    simp only [p]
    rw [sum_each_succ, Fin.sum_univ_succ u, pow_succ]
    exact ⟨by simpa using ((RatioLe.refl _).conv ih.1).trans step.1,
      by simpa [mul_comm] using step.2.trans ((RatioLe.refl _).conv ih.2)⟩

/-- The sum of two vectors of independent draws has independent coordinates. -/
theorem conv_each [AddGroup β] (p p' : Fin m → PMF β) : conv (each m p) (each m p') = each m fun i => conv (p i) (p' i) := by
  ext z
  rw [conv_apply, each_apply]
  have := mean_each_prod p' fun i y => p i (z i - y)
  simp only [mean, conv_apply, each_apply, Pi.sub_apply, mul_comm] at this ⊢
  exact this

end Common.Gauss
