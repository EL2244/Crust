import LowerBounds.Reject.Gauss.Proof.Inverse
import LowerBounds.Reject.Gauss.Proof.Point
import LowerBounds.Reject.Gauss.Proof.Vector
/-! # The bound for one party

If a test keeps each state of party `j` with chance at most `m`, it keeps at most `(1 + η) m · kept` of the mass, plus a
multiple of the simulation's error. At each response `z` we weigh the key parts that make `z` unlikely. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

variable {T R n : ℕ} {D : Type} (M : Model T R n D) (j : Fin T) (d : D)

namespace Model

instance : IsProbabilityMeasure (M.keyDist j) := by unfold keyDist; infer_instance
instance : IsProbabilityMeasure (M.pieceDist j) := by unfold pieceDist; infer_instance
instance : IsProbabilityMeasure (M.stateDist j) := by unfold stateDist; infer_instance

/-- The factor of polynomial `r` in the shift's variance, seen from an unscaled response. -/
def factor (r : Fin R) : ℝ := M.spread j r ^ 2 / M.pieceVar j r ^ 2

/-- The coefficients of the linear form in the key part that bounds the log density at the response `z`. -/
def coef (z : Vec R n) (rk : Fin R × Fin n) : ℝ := (∑ a, M.chal d a rk.2 * z (rk.1, a)) / M.pieceVar j rk.1

theorem factor_nonneg (r : Fin R) : 0 ≤ M.factor j r := by unfold factor; positivity

theorem measurable_pieceDensity : Measurable (M.pieceDensity j) := by unfold pieceDensity; fun_prop

theorem pieceDensity_nonneg (y : Vec R n) : 0 ≤ M.pieceDensity j y :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem measurable_mul : Measurable (M.mul d) := by unfold mul; fun_prop

theorem pieceVar_ne (h : M.PiecesOk) (r : Fin R) : M.pieceVar j r ≠ 0 := by
  have := h.1 r; have := h.2.1 j r
  exact (Real.toNNReal_pos.2 (by positivity)).ne'

theorem coe_pieceVar (h : M.PiecesOk) (r : Fin R) : (M.pieceVar j r : ℝ) = M.share j r * M.width r ^ 2 :=
  Real.coe_toNNReal _ (mul_nonneg (h.2.1 j r).le (sq_nonneg _))

theorem sum_coef (z u : Vec R n) : ∑ i, z i * M.mul d u i / M.pieceVar j i.1 = ∑ i, M.coef j d z i * u i := by
  simp only [Fintype.sum_prod_type, mul, coef, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

theorem sum_coef_sq (z : Vec R n) :
    ∑ i, M.coef j d z i ^ 2 * ((M.spread j i.1 ^ 2).toNNReal : ℝ) = form (M.chal d) (M.factor j) z := by
  simp only [Fintype.sum_prod_type, form, seen, coef, factor, Finset.mul_sum, Real.coe_toNNReal _ (sq_nonneg _)]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring

theorem lintegral_pieceDist (h : M.PiecesOk) {f : Vec R n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂M.pieceDist j = ∫⁻ y, ENNReal.ofReal (M.pieceDensity j y) * f y := by
  rw [pieceDist, pi_density (fun rk : Fin R × Fin n => M.pieceVar j rk.1) fun i => M.pieceVar_ne j h i.1]
  exact lintegral_withDensity_eq_lintegral_mul _ (M.measurable_pieceDensity j).ennreal_ofReal hf

/-- The step at one response `z`. -/
theorem one_point (h : M.PiecesOk) {K κ η : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η) (z : Vec R n)
    {F e : Vec R n → ℝ≥0∞} (hF : Measurable F) (he : Measurable e) (G m : ℝ≥0∞)
    (h1 : ∀ u, F u ^ (1 / 2 : ℝ) ≤ G ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ))
    (h2 : ∀ u, G ^ (1 / 2 : ℝ) ≤ F u ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ))
    (hm : ∀ᵐ u ∂M.keyDist j, F u ≤ m * ENNReal.ofReal (M.pieceDensity j (z - M.mul d u))) :
    ∫⁻ u, F u ∂M.keyDist j ≤ ENNReal.ofReal ((1 + η) * (exp (-κ) * (κ / level K) ^ κ)) * m *
        (ENNReal.ofReal (M.pieceDensity j z) * (ENNReal.ofReal (form (M.chal d) (M.factor j) z))⁻¹ ^ (κ / 2)) +
      ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * ∫⁻ u, e u ∂M.keyDist j := by
  have hL := level_pos hK
  have hφ : 0 < M.pieceDensity j z := Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (M.pieceVar_ne j h i.1)
  rcases (form_nonneg (M.chal d) (M.factor_nonneg j) z).eq_or_lt with hq | hq
  · rcases eq_or_ne m 0 with rfl | hm0
    · rw [lintegral_congr_ae (g := fun _ => 0) (hm.mono fun u hu => by simpa using hu)]; simp
    · rw [← hq, ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.top_rpow_of_pos (by positivity),
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hφ).ne',
        ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hm0)]
      simp
  set q := form (M.chal d) (M.factor j) z with hqd
  set χ := √q with hχd
  have hχ : 0 < χ := sqrt_pos.2 hq
  have hχ2 : χ ^ 2 = q := sq_sqrt hq.le
  let Y : Vec R n → ℝ := fun u => ∑ i, (-M.coef j d z i / χ) * u i
  have hY : Measurable Y := by fun_prop
  have hmap : (M.keyDist j).map Y = gaussianReal 0 1 := by
    rw [keyDist, map_linear]; congr 1
    have : ∑ i, (-M.coef j d z i / χ) ^ 2 * ((M.spread j i.1 ^ 2).toNNReal : ℝ) = q / χ ^ 2 := by
      rw [hqd, ← sum_coef_sq, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hχ2, div_self hq.ne', Real.toNNReal_one]
  have tr : ∀ {f : ℝ → ℝ≥0∞}, Measurable f → ∫⁻ u, f (Y u) ∂M.keyDist j = ∫⁻ y, f y ∂gaussianReal 0 1 :=
    fun hf => by rw [← hmap, lintegral_map hf hY]
  have hw := measurable_weight K
  have hr : 0 ≤ rarity K := by unfold rarity; positivity
  have hp := point (M.keyDist j) hF he (hw.comp hY) G (S := √(rarity K)) (sqrt_nonneg _) hη
    ((tr hw).trans (weight_mean hK))
    ((tr (f := fun y => weight K y ^ 2) (hw.pow_const 2)).trans_le (by rw [sq_sqrt hr]; exact weight_sq hK)) h1 h2
  refine hp.trans (add_le_add_left ?_ _)
  have hA : ∫⁻ u, (weight K ∘ Y) u * F u ^ (1 / 2 : ℝ) ∂M.keyDist j ≤
      (m * ENNReal.ofReal (M.pieceDensity j z)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (exp (-κ / 2) * (κ / (χ * level K)) ^ (κ / 2)) := by
    have hf : Measurable fun y => weight K y * ENNReal.ofReal (exp (-(χ * y) / 2)) := hw.mul (by fun_prop)
    refine le_trans ?_ (mul_le_mul_right (weight_exp hK hχ hκ hκ2) _)
    have hf' : Measurable fun u => weight K (Y u) * ENNReal.ofReal (exp (-(χ * Y u) / 2)) := hf.comp hY
    rw [← tr hf, ← lintegral_const_mul _ hf']
    refine lintegral_mono_ae (hm.mono fun u hu => ?_)
    have e1 : ∑ i, z i * M.mul d u i / M.pieceVar j i.1 = -(χ * Y u) := by
      rw [sum_coef, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    have e2 : M.pieceDensity j (z - M.mul d u) ≤ M.pieceDensity j z * exp (-(χ * Y u)) := by
      rw [← e1]; exact density_shift (fun i => M.pieceVar j i.1) (fun i => M.pieceVar_ne j h i.1) z (M.mul d u)
    have e3 : F u ^ (1 / 2 : ℝ) ≤ (m * ENNReal.ofReal (M.pieceDensity j z)) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (exp (-(χ * Y u) / 2)) := by
      rw [show exp (-(χ * Y u) / 2) = exp (-(χ * Y u)) ^ (1 / 2 : ℝ) by rw [← exp_mul]; congr 1; ring,
        ← ENNReal.ofReal_rpow_of_pos (exp_pos _), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc,
        ← ENNReal.ofReal_mul hφ.le]
      exact ENNReal.rpow_le_rpow (hu.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal e2) _)) (by norm_num)
    simp only [Function.comp]
    rw [mul_left_comm]; exact mul_le_mul_right e3 _
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow hA (by norm_num)) _).trans (le_of_eq ?_)
  have e4 : (exp (-κ / 2) * (κ / (χ * level K)) ^ (κ / 2)) ^ (2 : ℝ) =
      exp (-κ) * (κ / level K) ^ κ * q⁻¹ ^ (κ / 2) := by
    rw [mul_rpow (by positivity) (by positivity), ← exp_mul, ← rpow_mul (by positivity),
      show κ / (χ * level K) = κ / level K * χ⁻¹ by field_simp, mul_rpow (by positivity) (by positivity), ← hχ2,
      ← inv_pow, ← rpow_natCast, ← rpow_mul (by positivity), mul_assoc]
    congr 2 <;> congr 1 <;> push_cast <;> ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_half_sq, ENNReal.ofReal_rpow_of_nonneg (by positivity)
    (by norm_num), e4, ← ENNReal.ofReal_inv_of_pos hq, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (p := 1 + η) (by positivity)]
  ring

/-- The bound on the mean of one over the shift's variance, for party `j`. -/
def inverse (τ : ℝ) (w : Fin R → ℝ) : ℝ :=
  ∏ r, (w r / (M.factor j r * M.pieceVar j r * τ * (n - 2 * τ * w r))) ^ w r

/-- The share of its mass that party `j` keeps. -/
def kept (τ K κ : ℝ) (w : Fin R → ℝ) : ℝ := exp (-κ) * (κ / level K) ^ κ * M.inverse j τ w ^ (κ / 2)

theorem inverse_nonneg {τ : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ) (hw : Weights n τ w) : 0 ≤ M.inverse j τ w :=
  Finset.prod_nonneg fun r _ => rpow_nonneg (by
    have := M.factor_nonneg j r; have := sub_pos.2 (hw.2.2 r); have := hw.1 r; positivity) _

/-- The bound for one party, over all responses. -/
theorem one_party (h : M.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ) (hc : M.ChallengesOk τ)
    (hw : Weights n τ w) (hs : ∀ r, 0 < w r → M.spread j r ≠ 0) (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η)
    {F e : Vec R n → Vec R n → ℝ≥0∞} (hF : ∀ z, Measurable (F z)) (he : ∀ z, Measurable (e z))
    (G : Vec R n → ℝ≥0∞) (m : ℝ≥0∞)
    (h1 : ∀ z u, F z u ^ (1 / 2 : ℝ) ≤ G z ^ (1 / 2 : ℝ) + e z u ^ (1 / 2 : ℝ))
    (h2 : ∀ z u, G z ^ (1 / 2 : ℝ) ≤ F z u ^ (1 / 2 : ℝ) + e z u ^ (1 / 2 : ℝ))
    (hm : ∀ᵐ z, ∀ᵐ u ∂M.keyDist j, F z u ≤ m * ENNReal.ofReal (M.pieceDensity j (z - M.mul d u))) :
    ∫⁻ z, ∫⁻ u, F z u ∂M.keyDist j ≤ ENNReal.ofReal ((1 + η) * M.kept j τ K κ w) * m +
      ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * ∫⁻ z, ∫⁻ u, e z u ∂M.keyDist j := by
  have hL := level_pos hK
  have hq : Measurable fun z => (ENNReal.ofReal (form (M.chal d) (M.factor j) z))⁻¹ :=
    (measurable_form _ _).ennreal_ofReal.inv
  have hd : Measurable fun z => ENNReal.ofReal (M.pieceDensity j z) *
      (ENNReal.ofReal (form (M.chal d) (M.factor j) z))⁻¹ ^ (κ / 2) :=
    (M.measurable_pieceDensity j).ennreal_ofReal.mul (hq.pow_const _)
  refine (lintegral_mono_ae (hm.mono fun z hz =>
    M.one_point j d h hK hκ hκ2 hη z (hF z) (he z) (G z) m (h1 z) (h2 z) hz)).trans ?_
  rw [lintegral_add_left (hd.const_mul _), lintegral_const_mul _ hd,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← M.lintegral_pieceDist j h (hq.pow_const _)]
  refine add_le_add_left ?_ _
  have jen := ENNReal.lintegral_mul_norm_pow_le (μ := M.pieceDist j) hq.aemeasurable
    (g := fun _ => 1) aemeasurable_const (p := κ / 2) (q := 1 - κ / 2) (by positivity) (by linarith) (by ring)
  simp only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at jen
  have inv := inverse_form (M.chal d) (fun r => M.pieceVar j r) (M.factor_nonneg j) hτ (hc d).1 (hc d).2 hw
    fun r hr => by
      have h0 : (0 : ℝ) < M.pieceVar j r := by exact_mod_cast pos_iff_ne_zero.2 (M.pieceVar_ne j h r)
      have := sq_pos_of_ne_zero (hs r hr)
      unfold factor; positivity
  have hi := M.inverse_nonneg j hτ hw
  refine (mul_le_mul_right (jen.trans (ENNReal.rpow_le_rpow inv (by positivity))) _).trans (le_of_eq ?_)
  change _ * ENNReal.ofReal (M.inverse j τ w) ^ (κ / 2) = _
  rw [ENNReal.ofReal_rpow_of_nonneg hi (by positivity), mul_right_comm, ← ENNReal.ofReal_mul (by positivity), kept,
    mul_assoc (1 + η)]

end Model
end LowerBounds.Reject.Gauss
