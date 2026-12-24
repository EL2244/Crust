import LowerBounds.Reject.Discrete.Proof.Dither
/-! # The step at one response, with a tilted key part

The weight is an exponential of a linear form in the key part, scaled so that each polynomial has its share `w r` of the
form's variance and the whole tilt is at most `l` deviations. -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open MeasureTheory ProbabilityTheory Real Set Common Gauss
open scoped ENNReal NNReal

theorem le_exp_neg_add {y A B : ℝ} (hB : 0 ≤ B) (h1 : y ≤ 1) (h2 : y ≤ exp (-A + B)) : y ≤ exp (-A) + B := by
  rcases le_total A B with h | h
  · linarith [add_one_le_exp (-A)]
  · have h3 : exp (-A + B) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have h4 : exp (-A) = exp (-A + B) * exp (-B) := by rw [← exp_add]; congr 1; ring
    nlinarith [add_one_le_exp (-B), exp_pos (-A + B)]

theorem exp_neg_le_mix {l χ L I J κ : ℝ} (hl : 0 < l) (hχ : 0 < χ) (hL : 0 < L) (hI : 0 < I) (hJ : 0 < J) (hκ : 0 < κ)
    (hκ2 : κ ≤ 2 / 3) : exp (-(l / χ * L)) ≤
      exp (-κ) * (κ * I / l) ^ κ * J ^ (κ / 2) * (κ / I * L⁻¹ + κ / 2 / J * χ ^ 2 + (1 - 3 / 2 * κ)) := by
  refine (exp_neg_le_rpow (by positivity) hκ).trans ?_
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := κ) (w₂ := κ / 2) (w₃ := 1 - 3 / 2 * κ) (p₁ := (I * L)⁻¹)
    (p₂ := χ ^ 2 / J) (p₃ := 1) hκ.le (by positivity) (by linarith) (by positivity) (by positivity) zero_le_one (by ring)
  have e : (κ / (l / χ * L)) ^ κ = (κ * I / l) ^ κ * J ^ (κ / 2) * ((I * L)⁻¹ ^ κ * (χ ^ 2 / J) ^ (κ / 2)) := by
    rw [show κ / (l / χ * L) = κ * I / l * ((I * L)⁻¹ * χ) by field_simp, mul_rpow (by positivity) (by positivity),
      mul_rpow (by positivity) hχ.le, div_rpow (sq_nonneg χ) hJ.le, ← rpow_natCast χ, ← rpow_mul hχ.le,
      show ((2 : ℕ) : ℝ) * (κ / 2) = κ by push_cast; ring]
    have := rpow_pos_of_pos hJ (κ / 2)
    field_simp
  rw [one_rpow, mul_one, mul_one] at h
  rw [e, ← mul_assoc, ← mul_assoc (exp (-κ))]
  refine mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (by positivity)
  field_simp

variable {T R n : ℕ} {D : Type} (M : Model T R n D) (j : Fin T) (d : D) (τ : ℝ) (ρ w : Fin R → ℝ)

namespace Model

/-- The continuous model with the widened pieces. -/
abbrev noisy : Gauss.Model T R n D := M.smooth (fun _ => ρ) 0

/-- The length of the shift on polynomial `r` over the root of its weight, in widths of the widened piece. -/
def scale (r : Fin R) : ℝ := √(n * τ * ρ r ^ 2 / (M.lifted j r * w r))

/-- A sum of squares of the linear form's coefficients. -/
def squares (c : Fin R → ℝ) (z : Gauss.Vec R n) : ℝ := ∑ i, c i.1 * (M.noisy ρ).coef j d z i ^ 2

theorem squares_eq (c : Fin R → ℝ) (z : Gauss.Vec R n) :
    M.squares j d ρ c z = form ((M.noisy ρ).chal d) (fun r => c r / M.lifted j r ^ 2) z := by
  simp only [squares, Fintype.sum_prod_type, form, seen, Gauss.Model.coef, Finset.mul_sum, M.smooth_var]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring

/-- The sum of fourth powers that measures how far the tails fall short of a Gaussian's. -/
def fourth (z : Gauss.Vec R n) : ℝ := ∑ i, ρ i.1 ^ 4 / M.scale j τ ρ w i.1 ^ 3 * (M.noisy ρ).coef j d z i ^ 4

/-- The squared norm by which the tilt is divided. -/
def norm2 (z : Gauss.Vec R n) : ℝ := max (M.squares j d ρ (fun r => ρ r ^ 2 / M.scale j τ ρ w r ^ 2) z) (3 / 4)

/-- The bound on what is kept at the response `z`. -/
def keptAt (c l κ I J : ℝ) (z : Gauss.Vec R n) : ℝ≥0∞ :=
  .ofReal (exp (-κ) * (κ * I / l) ^ κ * J ^ (κ / 2)) *
      (.ofReal (κ / I) * (ENNReal.ofReal (M.squares j d ρ (fun r => ρ r ^ 2 / M.scale j τ ρ w r) z))⁻¹ +
        .ofReal (κ / 2 / J) * .ofReal (M.norm2 j d τ ρ w z) + .ofReal (1 - 3 / 2 * κ)) +
    .ofReal (1.54 * c * l ^ 3) * .ofReal (M.fourth j d τ ρ w z) +
    .ofReal (exp (M.squares j d ρ (fun r => ρ r ^ 2 / 4) z) - 1)

variable {τ ρ w}

theorem squares_nonneg {c : Fin R → ℝ} (hc : ∀ r, 0 ≤ c r) (z : Gauss.Vec R n) : 0 ≤ M.squares j d ρ c z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hc _) (sq_nonneg _)

theorem le_keptAt {c l κ I J y : ℝ} (hs : ∀ r, 0 < M.scale j τ ρ w r) (hc : 0 ≤ c) (hl : 0 < l) (hκ : 0 < κ)
    (hκ2 : κ ≤ 2 / 3) (hI : 0 < I) (hJ : 0 < J) (z : Gauss.Vec R n) (h1 : y ≤ 1)
    (h2 : y ≤ exp (-(l / √(M.norm2 j d τ ρ w z) * M.squares j d ρ (fun r => ρ r ^ 2 / M.scale j τ ρ w r) z) +
      c * (l / √(M.norm2 j d τ ρ w z)) ^ 3 * M.fourth j d τ ρ w z)) :
    .ofReal (y * exp (M.squares j d ρ (fun r => ρ r ^ 2 / 4) z)) ≤ M.keptAt j d τ ρ w c l κ I J z := by
  have hN : 3 / 4 ≤ M.norm2 j d τ ρ w z := le_max_right _ _
  have hF : 0 ≤ M.fourth j d τ ρ w z := Finset.sum_nonneg fun i _ => by have := hs i.1; positivity
  have hL := M.squares_nonneg j d (ρ := ρ) (c := fun r => ρ r ^ 2 / M.scale j τ ρ w r) (fun r => by
    have := hs r; positivity) z
  have hq : 1 ≤ exp (M.squares j d ρ (fun r => ρ r ^ 2 / 4) z) :=
    one_le_exp (M.squares_nonneg j d (fun r => by positivity) z)
  unfold keptAt
  generalize M.squares j d ρ (fun r => ρ r ^ 2 / M.scale j τ ρ w r) z = L at *
  generalize exp (M.squares j d ρ (fun r => ρ r ^ 2 / 4) z) = E at *
  generalize M.fourth j d τ ρ w z = U at *
  generalize M.norm2 j d τ ρ w z = N at *
  have hχ : 0.866 ≤ √N := le_sqrt_of_sq_le (by linarith)
  have hχ0 : 0 < √N := by linarith
  rcases hL.eq_or_lt with rfl | hL
  · rw [ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', top_add,
      top_add, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    simp
  have h3 := le_exp_neg_add (by positivity) h1 h2
  have h4 := exp_neg_le_mix hl hχ0 hL hI hJ hκ hκ2
  rw [sq_sqrt (by linarith)] at h4
  have h5 : c * (l / √N) ^ 3 * U ≤ 1.54 * c * l ^ 3 * U := by
    have : (l / √N) ^ 3 ≤ 1.54 * l ^ 3 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have : (0.866 : ℝ) ^ 3 ≤ √N ^ 3 := by gcongr
      nlinarith [pow_pos hl 3]
    calc _ ≤ c * (1.54 * l ^ 3) * U := by gcongr
      _ = _ := by ring
  have h6 : 0 ≤ 1 - 3 / 2 * κ := by linarith
  have hN0 : 0 ≤ N := by linarith
  rw [← ENNReal.ofReal_inv_of_pos hL, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) h6,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hq)])

theorem lintegral_tilt {m : Fin R → ℝ → ℝ}
    (hm : ∀ r t, 0 < m r t ∧ mean (M.key j r) (fun u => ENNReal.ofReal (exp (t * u))) = ENNReal.ofReal (m r t))
    (x k : Fin R × Fin n → ℝ) (hk : ∀ i, 0 < k i) :
    ∫⁻ u, ENNReal.ofReal (∏ i, exp (x i * u i) / k i) ∂M.keyDist j = .ofReal (∏ i, m i.1 (x i) / k i) := by
  simp_rw [ENNReal.ofReal_prod_of_nonneg fun i _ => (div_pos (exp_pos _) (hk i)).le,
    ENNReal.ofReal_prod_of_nonneg fun i _ => (div_pos (hm _ _).1 (hk i)).le]
  rw [keyDist, lintegral_pi_prod _ (f := fun i (u : ℤ) => ENNReal.ofReal (exp (x i * u) / k i))
    fun i => measurable_of_countable _]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp_rw [lintegral_toMeasure, ENNReal.ofReal_div_of_pos (hk i), div_eq_mul_inv]
  rw [mean_mul_const, (hm _ _).2]

/-- The step at one noisy response `z`. -/
theorem tilt_point {c l κ I J η : ℝ} (hs : ∀ r, 0 < M.scale j τ ρ w r) (hc : 0 ≤ c) (hT : ∀ r, Tilt (M.key j r) (ρ r) c)
    (hl : 0 < l) (hκ : 0 < κ) (hκ2 : κ ≤ 2 / 3) (hI : 0 < I) (hJ : 0 < J) (hη : 0 < η) (z : Gauss.Vec R n)
    (F e : Vec R n → ℝ≥0∞) (G m : ℝ≥0∞)
    (h1 : ∀ u, F u ^ (1 / 2 : ℝ) ≤ G ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ))
    (h2 : ∀ u, G ^ (1 / 2 : ℝ) ≤ F u ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ))
    (hm : ∀ u, M.keyDist j {u} ≠ 0 → F u ≤ m * .ofReal ((M.noisy ρ).pieceDensity j (z - (M.noisy ρ).mul d (cast u)))) :
    ∫⁻ u, F u ∂M.keyDist j ≤ .ofReal (1 + η) * m * (.ofReal ((M.noisy ρ).pieceDensity j z) *
      M.keptAt j d τ ρ w c l κ I J z) + .ofReal ((1 + 1 / η) * (1 + exp (l ^ 2 / 2)) ^ 2) * ∫⁻ u, e u ∂M.keyDist j := by
  choose μ g hμ hup hg using hT
  have hS := M.smooth_ok (fun _ => ρ) 0
  have hφ := (M.noisy ρ).pieceDensity_nonneg j z
  have hN : 3 / 4 ≤ M.norm2 j d τ ρ w z := le_max_right _ _
  obtain ⟨χ, hχd⟩ : ∃ χ, χ = √(M.norm2 j d τ ρ w z) := ⟨_, rfl⟩
  have hχ : 0 < χ := hχd ▸ sqrt_pos.2 (by linarith)
  obtain ⟨a, ha⟩ : ∃ a, a = (M.noisy ρ).coef j d z := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin R × Fin n → ℝ, ∀ i, t i = l / χ * (a i / M.scale j τ ρ w i.1) := ⟨_, fun _ => rfl⟩
  have μ0 : ∀ r, μ r 0 = 1 := fun r => by
    have := (hμ r 0).2
    simp only [zero_mul, exp_zero, ENNReal.ofReal_one, mean_const] at this
    exact ENNReal.ofReal_eq_one.1 this.symm
  have k0 : ∀ i : Fin R × Fin n, 0 < μ i.1 (-t i) := fun i => (hμ _ _).1
  have hW2 : ∫⁻ u, ENNReal.ofReal (∏ i, exp (-t i * u i) / μ i.1 (-t i)) ^ 2 ∂M.keyDist j ≤
      .ofReal (exp (l ^ 2 / 2) ^ 2) := by
    have e : ∀ u : Vec R n, ENNReal.ofReal (∏ i, exp (-t i * u i) / μ i.1 (-t i)) ^ 2 =
        .ofReal (∏ i, exp ((-t i + -t i) * u i) / μ i.1 (-t i) ^ 2) := fun u => by
      rw [← ENNReal.ofReal_pow (Finset.prod_nonneg fun i _ => (div_pos (exp_pos _) (k0 i)).le), ← Finset.prod_pow]
      congr 1; exact Finset.prod_congr rfl fun i _ => by rw [div_pow, add_mul, exp_add, sq]
    simp_rw [e]
    rw [M.lintegral_tilt j hμ _ _ fun i => pow_pos (k0 i) 2]
    refine ENNReal.ofReal_le_ofReal ((Finset.prod_le_prod₀ (g := fun i => exp (ρ i.1 ^ 2 * t i ^ 2))
      (fun i _ => (div_pos (hμ _ _).1 (pow_pos (k0 i) 2)).le) fun i _ => ?_).trans ?_)
    · have u1 := hup i.1 (-t i) (-t i)
      have u2 := hup i.1 (-t i) (t i)
      rw [neg_add_cancel, μ0] at u2
      have u3 := mul_le_mul u1 u2 zero_le_one (mul_pos (k0 i) (exp_pos _)).le
      rw [mul_one, mul_mul_mul_comm, ← exp_add] at u3
      rw [div_le_iff₀ (pow_pos (k0 i) 2)]
      refine u3.trans (le_of_eq ?_)
      rw [mul_comm, sq (μ i.1 (-t i))]; congr 2; ring
    · rw [← exp_sum, ← exp_nat_mul, exp_le_exp]
      have e2 : ∑ i, ρ i.1 ^ 2 * t i ^ 2 =
          l ^ 2 * (M.squares j d ρ (fun r => ρ r ^ 2 / M.scale j τ ρ w r ^ 2) z / χ ^ 2) := by
        rw [squares, ← ha, Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [ht]; ring
      have e3 : M.squares j d ρ (fun r => ρ r ^ 2 / M.scale j τ ρ w r ^ 2) z / χ ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity), hχd, sq_sqrt (by linarith)]; exact le_max_left _ _
      rw [e2]; push_cast; nlinarith [mul_le_mul_of_nonneg_left e3 (sq_nonneg l)]
  have hp := point (M.keyDist j) (F := F) (e := e) (W := fun u => ENNReal.ofReal (∏ i, exp (-t i * u i) / μ i.1 (-t i)))
    (measurable_of_countable _) (measurable_of_countable _) (measurable_of_countable _) G (exp_pos _).le hη
    (by rw [M.lintegral_tilt j hμ _ _ k0]; simp [(k0 _).ne']) hW2 h1 h2
  refine hp.trans (add_le_add_left ?_ _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ i, a i * g i.1 (-t i) := ⟨_, rfl⟩
  have hA : ∫⁻ u, ENNReal.ofReal (∏ i, exp (-t i * u i) / μ i.1 (-t i)) * F u ^ (1 / 2 : ℝ) ∂M.keyDist j ≤
      (m * .ofReal ((M.noisy ρ).pieceDensity j z)) ^ (1 / 2 : ℝ) *
        .ofReal (exp ((Y + M.squares j d ρ (fun r => ρ r ^ 2 / 4) z) / 2)) := by
    have e3 : ∀ u, M.keyDist j {u} ≠ 0 → ENNReal.ofReal (∏ i, exp (-t i * u i) / μ i.1 (-t i)) * F u ^ (1 / 2 : ℝ) ≤
        (m * .ofReal ((M.noisy ρ).pieceDensity j z)) ^ (1 / 2 : ℝ) *
          .ofReal (∏ i, exp ((-t i + a i / 2) * u i) / μ i.1 (-t i)) := fun u hu => by
      have e2 := density_shift (fun i => (M.noisy ρ).pieceVar j i.1) (fun i => (M.noisy ρ).pieceVar_ne j hS i.1) z
        ((M.noisy ρ).mul d (cast u))
      rw [(M.noisy ρ).sum_coef, ← ha] at e2
      have e4 : ∏ i, exp ((-t i + a i / 2) * u i) / μ i.1 (-t i) =
          exp (∑ i, a i * cast u i) ^ (1 / 2 : ℝ) * ∏ i, exp (-t i * u i) / μ i.1 (-t i) := by
        rw [← exp_mul, Finset.sum_mul, exp_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [← mul_div_assoc, ← exp_add, cast]; congr 2; ring
      rw [e4, ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_comm, ← ENNReal.ofReal_rpow_of_pos (exp_pos _),
        ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc, ← ENNReal.ofReal_mul hφ]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow ((hm u hu).trans
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal e2) _)) (by norm_num)) _
    refine (lintegral_mono_ae (ae_iff_of_countable.2 e3)).trans ?_
    rw [lintegral_const_mul _ (measurable_of_countable _), M.lintegral_tilt j hμ _ _ k0]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    rw [hY, squares, ← ha, ← Finset.sum_add_distrib, Finset.sum_div, exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => (div_pos (hμ _ _).1 (k0 i)).le) fun i _ => ?_
    rw [div_le_iff₀' (k0 i)]
    refine (hup i.1 (-t i) (a i / 2)).trans (le_of_eq ?_)
    congr 2; ring
  have hat : ∀ i, a i = χ * M.scale j τ ρ w i.1 / l * t i := fun i => by have := hs i.1; rw [ht]; field_simp
  have y1 : exp Y ≤ 1 := by
    rw [exp_le_one_iff, hY]
    refine Finset.sum_nonpos fun i _ => ?_
    have := hs i.1
    have h3 : 0 ≤ χ * M.scale j τ ρ w i.1 / l := by positivity
    rw [hat i]; nlinarith [mul_nonneg h3 (hg i.1 (-t i)).1]
  have y2 : exp Y ≤ exp (-(l / χ * M.squares j d ρ (fun r => ρ r ^ 2 / M.scale j τ ρ w r) z) +
      c * (l / χ) ^ 3 * M.fourth j d τ ρ w z) := by
    rw [exp_le_exp, hY, squares, fourth, ← ha, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hs i.1
    have h3 : 0 ≤ χ * M.scale j τ ρ w i.1 / l := by positivity
    have h4 := mul_le_mul_of_nonneg_left (hg i.1 (-t i)).2 h3
    have h5 : -(l / χ * (ρ i.1 ^ 2 / M.scale j τ ρ w i.1 * a i ^ 2)) +
        c * (l / χ) ^ 3 * (ρ i.1 ^ 4 / M.scale j τ ρ w i.1 ^ 3 * a i ^ 4) =
        -(χ * M.scale j τ ρ w i.1 / l * (ρ i.1 ^ 2 * (-t i) ^ 2 - c * ρ i.1 ^ 4 * (-t i) ^ 4)) := by
      rw [ht]; field_simp; ring
    rw [h5]
    calc a i * g i.1 (-t i) = -(χ * M.scale j τ ρ w i.1 / l * (-t i * g i.1 (-t i))) := by
          conv_lhs => rw [hat i]
          ring
      _ ≤ _ := neg_le_neg h4
  rw [hχd] at y2
  have fin := M.le_keptAt j d hs hc hl hκ hκ2 hI hJ z y1 y2
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow hA (by norm_num)) _).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_half_sq, ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul,
    div_mul_cancel₀ _ two_ne_zero, exp_add, mul_assoc m, mul_assoc _ m]
  gcongr

end Model
end LowerBounds.Reject.Discrete
