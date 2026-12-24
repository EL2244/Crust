import RimeCapped.Statement.Laws
import Flurry.Proof.HintStep
/-! # A normal vector seen through a normal density -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix Real Common Gauss Flurry.Bridged
open scoped ENNReal MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem phi1_sqrt {a : ℝ} (ha : 0 < a) (x : ℝ) : phi1 √a x = dens a x := by
  rw [phi1, rho, dens, sq_sqrt ha.le, ← sqrt_mul ha.le, mul_comm a]
/-- Completing the square in one coordinate. -/
theorem dens_mul {D v : ℝ} (hD : 0 < D) (hv : D < v) (m u y : ℝ) :
    dens D (y - m) * dens (v - D) (u - y) = dens v (u - m) * dens (D * (v - D) / v) (y - (m + D / v * (u - m))) := by
  have h1 : 0 < v - D := sub_pos.2 hv
  have h2 : 0 < v := hD.trans hv
  unfold dens
  rw [div_mul_div_comm, div_mul_div_comm, ← exp_add, ← exp_add, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
  congr 2
  · field_simp; ring
  · field_simp
theorem measurable_dens (a : ℝ) : Measurable (dens a) := by unfold dens; fun_prop
theorem dens_nonneg' (v x : ℝ) : 0 ≤ dens v x := by unfold dens; positivity
omit [DecidableEq ι] in
theorem measurable_weight (w u : ι → ℝ) : Measurable fun y : E ι => ENNReal.ofReal (∏ i, dens (w i) (u i - y i)) :=
  ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => (measurable_dens _).comp (by fun_prop))
theorem lintegral_diagonal (m : E ι) {w : ι → ℝ} (hw : ∀ i, 0 < w i) {G : E ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y ∂N m (diagonal w) = ∫⁻ y : E ι, .ofReal (∏ i, dens (w i) (y i - m i)) * G y := by
  have e : diagonal w = diagonal fun i => √(w i) ^ 2 := congrArg _ (funext fun i => (sq_sqrt (hw i).le).symm)
  have hm : Measurable fun x : E ι => ENNReal.ofReal (phi (fun i => √(w i)) (x - m).ofLp) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))
  rw [e, N_diag_eq_withDensity m fun i => sqrt_pos.2 (hw i), lintegral_withDensity_eq_lintegral_mul _ hm hG]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply, phi, phi1_sqrt (hw _)]
  rfl

/-- The weight of u around y, for y normal around m, is the weight of u around m times a normal law of y. -/
theorem tilt {D : ℝ} (hD : 0 < D) {v : ι → ℝ} (hv : ∀ i, D < v i) (m : E ι) (u : ι → ℝ) {G : E ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, .ofReal (∏ i, dens (v i - D) (u i - y i)) * G y ∂N m (diagonal fun _ => D) =
      .ofReal (∏ i, dens (v i) (u i - m i)) * ∫⁻ y, G y ∂N (WithLp.toLp 2 fun i => m i + D / v i * (u i - m i))
        (diagonal fun i => D * (v i - D) / v i) := by
  rw [lintegral_diagonal m (fun _ => hD) (G := fun y => .ofReal (∏ i, dens (v i - D) (u i - y i)) * G y)
      ((measurable_weight _ u).mul hG),
    lintegral_diagonal _ (fun i => div_pos (mul_pos hD (sub_pos.2 (hv i))) (hD.trans (hv i))) hG,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => dens_nonneg' _ _),
    ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => dens_nonneg' _ _), ← prod_mul_distrib, ← prod_mul_distrib]
  simp only [dens_mul hD (hv _)]

theorem lintegral_sum (L : Matrix ι ι ℝ) (μ μ' : E ι) {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS' : S'.PosSemidef)
    {G : E ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, ∫⁻ V, G (V + app L y) ∂N μ' S' ∂N μ S = ∫⁻ V, G V ∂N (app L μ + μ') (L * S * Lᵀ + S') := by
  have hΦ : Continuous fun p : E ι × E ι => app L p.1 + app 1 p.2 :=
    ((continuous_app L).comp continuous_fst).add ((continuous_app 1).comp continuous_snd)
  have m := map_two L 1 μ μ' hS hS'
  rw [transpose_one, Matrix.one_mul, Matrix.mul_one, show app 1 μ' = μ' by simp [app]] at m
  rw [← m, lintegral_map hG hΦ.measurable, lintegral_prod (fun p : E ι × E ι => G (app L p.1 + app 1 p.2))
    (hG.comp hΦ.measurable).aemeasurable]
  simp [app, add_comm]

/-- For V around b s with covariance b, and a centre y drawn from V, the weight of u around y and the vector that is left after u are those of
the known centre C s and of an independent normal vector. -/
theorem seen {b : Matrix ι ι ℝ} (hb : b.PosDef) (C : Matrix ι ι ℝ) {D : ℝ} (hD : 0 < D) {v : ι → ℝ} (hv : ∀ i, D < v i)
    (hb' : (b - Cᵀ * diagonal (fun _ => D)⁻¹ * C).PosSemidef) (s u : E ι) {G : E ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ V, ∫⁻ y, .ofReal (∏ i, dens (v i - D) (u i - y i)) * G (V - app (Cᵀ * diagonal v⁻¹) u)
      ∂N (app (C * b⁻¹) V) (diagonal (fun _ => D) - C * b⁻¹ * Cᵀ) ∂N (app b s) b =
    .ofReal (∏ i, dens (v i) (u i - app C s i)) *
      ∫⁻ V, G V ∂N (app (b - Cᵀ * diagonal v⁻¹ * C) s) (b - Cᵀ * diagonal v⁻¹ * C) := by
  set L : Matrix ι ι ℝ := Cᵀ * diagonal (fun _ : ι => D)⁻¹ with hL
  set t : E ι := app (Cᵀ * diagonal v⁻¹) u with ht
  have hm : Measurable fun p : E ι × E ι => G (p.2 + app L p.1 - t) :=
    hG.comp ((measurable_snd.add ((continuous_app L).measurable.comp measurable_fst)).sub_const t)
  have st := step hb C (v := fun _ => D) (fun _ => hD) hb' s
    (F := fun p => .ofReal (∏ i, dens (v i - D) (u i - p.1 i)) * G (p.2 + app L p.1 - t))
    (((measurable_weight _ u).comp measurable_fst).mul hm)
  simp only [← hL, sub_add_cancel] at st
  rw [st]
  have hI : Measurable fun y : E ι => ∫⁻ V, G (V + app L y - t) ∂N (app (b - L * C) s) (b - L * C) := hm.lintegral_prod_right'
  have pos (i) : 0 < v i := hD.trans (hv i)
  have hΔ : (diagonal fun i => D * (v i - D) / v i).PosSemidef :=
    PosSemidef.diagonal fun i => (div_pos (mul_pos hD (sub_pos.2 (hv i))) (pos i)).le
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [tilt hD hv _ _ hI, lintegral_sum L _ _ hΔ hb' (G := fun V => G (V - t)) (hG.comp (measurable_sub_const t)),
    lintegral_shift _ _ (F := fun V => G (V - t)) (hG.comp (measurable_sub_const t)), lintegral_shift _ _ hG]
  have cov : L * (diagonal fun i => D * (v i - D) / v i) * Lᵀ + (b - L * C) = b - Cᵀ * diagonal v⁻¹ * C := by
    have e : diagonal (fun _ : ι => D)⁻¹ * (diagonal fun i => D * (v i - D) / v i) * diagonal (fun _ : ι => D)⁻¹ =
        diagonal (fun _ : ι => D)⁻¹ - diagonal v⁻¹ := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_sub]
      refine congrArg _ (funext fun i => ?_)
      have := pos i
      simp only [Pi.inv_apply]; field_simp
    calc _ = Cᵀ * (diagonal (fun _ : ι => D)⁻¹ * (diagonal fun i => D * (v i - D) / v i) * diagonal (fun _ : ι => D)⁻¹) * C +
          (b - L * C) := by simp only [hL, transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [e, Matrix.mul_sub, Matrix.sub_mul, ← hL]; abel
  have mid : app L (WithLp.toLp 2 fun i => app C s i + D / v i * (u i - app C s i)) + app (b - L * C) s - t =
      app (b - Cᵀ * diagonal v⁻¹ * C) s := by
    have e : diagonal (fun _ : ι => D)⁻¹ *ᵥ (fun i => app C s i + D / v i * (u i - app C s i)) =
        diagonal (fun _ : ι => D)⁻¹ *ᵥ (C *ᵥ s.ofLp) + diagonal v⁻¹ *ᵥ u.ofLp - diagonal v⁻¹ *ᵥ (C *ᵥ s.ofLp) := by
      funext i
      have := pos i
      simp only [mulVec_diagonal, Pi.inv_apply, Pi.add_apply, Pi.sub_apply]; field_simp; ring
    ext i
    simp only [app, hL, ht, ← mulVec_mulVec, e, sub_mulVec, mulVec_add, mulVec_sub, PiLp.add_apply, PiLp.sub_apply,
      Pi.add_apply, Pi.sub_apply]
    ring
  rw [cov, ← mid]
  simp only [add_sub_right_comm]
end RimeCapped
