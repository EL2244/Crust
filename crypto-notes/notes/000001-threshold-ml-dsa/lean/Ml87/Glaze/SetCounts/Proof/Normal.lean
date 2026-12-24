import Ml87.Glaze.SetCounts.Proof.Density
import Ml87.Glaze.SetCounts.Proof.Base
-- A copy of `Glaze.SetCounts.Proof.Normal` at the constants of ML-DSA-87.
/-! # Normal vectors: splitting, joining, and a vector seen through a density -/
set_option linter.unusedSectionVars false
noncomputable section
namespace SetCounts
open Common Common.Gauss Flurry.Bridged Finset Function Classical Real MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem measurable_dens (a : ℝ) : Measurable (dens a) := by unfold dens; fun_prop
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
theorem tilt {D v : ι → ℝ} (hD : ∀ i, 0 < D i) (hv : ∀ i, D i < v i) (m : E ι) (u : ι → ℝ) {G : E ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, .ofReal (∏ i, dens (v i - D i) (u i - y i)) * G y ∂N m (diagonal D) =
      .ofReal (∏ i, dens (v i) (u i - m i)) * ∫⁻ y, G y ∂N (WithLp.toLp 2 fun i => m i + D i / v i * (u i - m i)) (diagonal fun i => D i * (v i - D i) / v i) := by
  rw [lintegral_diagonal m hD (G := fun y => .ofReal (∏ i, dens (v i - D i) (u i - y i)) * G y) ((measurable_weight _ u).mul hG),
    lintegral_diagonal _ (fun i => div_pos (mul_pos (hD i) (sub_pos.2 (hv i))) ((hD i).trans (hv i))) hG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => dens_nonneg _ _),
    ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => dens_nonneg _ _), ← prod_mul_distrib, ← prod_mul_distrib]
  simp only [dens_mul (hD _) (hv _)]
theorem lintegral_sum (L : Matrix ι ι ℝ) (μ μ' : E ι) {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS' : S'.PosSemidef) {G : E ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, ∫⁻ V, G (V + app L y) ∂N μ' S' ∂N μ S = ∫⁻ V, G V ∂N (app L μ + μ') (L * S * Lᵀ + S') := by
  have hΦ : Continuous fun p : E ι × E ι => app L p.1 + app 1 p.2 := ((continuous_app L).comp continuous_fst).add ((continuous_app 1).comp continuous_snd)
  have m := map_two L 1 μ μ' hS hS'
  rw [transpose_one, Matrix.one_mul, Matrix.mul_one, show app 1 μ' = μ' by simp [app]] at m
  rw [← m, lintegral_map hG hΦ.measurable, lintegral_prod (fun p : E ι × E ι => G (app L p.1 + app 1 p.2)) (hG.comp hΦ.measurable).aemeasurable]
  simp [app, add_comm]
/-- Precisions add. -/
theorem add_law {a b : Matrix ι ι ℝ} (ha : a.PosSemidef) (hb : b.PosSemidef) (s : E ι) {G : E ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ u, ∫⁻ V, G (V + u) ∂N (app b s) b ∂N (app a s) a = ∫⁻ V, G V ∂N (app (b + a) s) (b + a) := by
  have := lintegral_sum 1 (app a s) (app b s) ha hb hG
  simpa [app, add_mulVec, add_comm] using this
theorem lintegral_still (μ : E ι) {G : E ι → ℝ≥0∞} (hG : Measurable G) : ∫⁻ u, G u ∂N μ 0 = G μ := by
  rw [lintegral_N _ _ hG]; simp
/-- The account that is left and the vector of the new slot are independent. -/
theorem split_law {b : Matrix ι ι ℝ} {a : ι → ℝ} (ha : a = 0 ∨ ∀ i, 0 < a i) (h : (b - diagonal a).PosSemidef) (s : E ι) {G : E ι × E ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ V, ∫⁻ u, G (u, V - u) ∂N (app (diagonal a * b⁻¹) V) (diagonal a - diagonal a * b⁻¹ * diagonal a) ∂N (app b s) b =
      ∫⁻ u, ∫⁻ V, G (u, V) ∂N (app (b - diagonal a) s) (b - diagonal a) ∂N (app (diagonal a) s) (diagonal a) := by
  rcases ha with rfl | ha
  · have z : diagonal (0 : ι → ℝ) = 0 := diagonal_zero
    simp only [z, Matrix.zero_mul, sub_zero]
    rw [lintegral_still _ hG.lintegral_prod_right']
    refine lintegral_congr fun V => ?_
    rw [lintegral_still _ (G := fun u => G (u, V - u)) (hG.comp (by fun_prop))]
    simp [app]
  · have hb : b.PosDef := by simpa using (PosDef.diagonal ha).add_posSemidef h
    have e : (diagonal a)ᵀ * diagonal a⁻¹ = 1 := by
      rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun i => mul_inv_cancel₀ (ha i).ne')
    have st := step hb (diagonal a) ha (by rwa [e, Matrix.one_mul]) s hG
    rw [e, Matrix.one_mul, diagonal_transpose] at st
    simpa only [app, one_mulVec, WithLp.toLp_ofLp] using st
/-- For V around b s with covariance b, and a centre y drawn from V, the weight of u around y and the vector that is left after u are those of the known centre C s and of an independent normal vector. -/
theorem seen {b : Matrix ι ι ℝ} (hb : b.PosDef) (C : Matrix ι ι ℝ) {D v : ι → ℝ} (hD : ∀ i, 0 < D i) (hv : ∀ i, D i < v i)
    (hb' : (b - Cᵀ * diagonal D⁻¹ * C).PosSemidef) (s u : E ι) {G : E ι → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ V, ∫⁻ y, .ofReal (∏ i, dens (v i - D i) (u i - y i)) * G (V - app (Cᵀ * diagonal v⁻¹) u) ∂N (app (C * b⁻¹) V) (diagonal D - C * b⁻¹ * Cᵀ) ∂N (app b s) b =
    .ofReal (∏ i, dens (v i) (u i - app C s i)) * ∫⁻ V, G V ∂N (app (b - Cᵀ * diagonal v⁻¹ * C) s) (b - Cᵀ * diagonal v⁻¹ * C) := by
  set L : Matrix ι ι ℝ := Cᵀ * diagonal D⁻¹ with hL
  set t : E ι := app (Cᵀ * diagonal v⁻¹) u with ht
  have hm : Measurable fun p : E ι × E ι => G (p.2 + app L p.1 - t) := hG.comp ((measurable_snd.add ((continuous_app L).measurable.comp measurable_fst)).sub_const t)
  have st := step hb C hD hb' s (F := fun p => .ofReal (∏ i, dens (v i - D i) (u i - p.1 i)) * G (p.2 + app L p.1 - t)) (((measurable_weight _ u).comp measurable_fst).mul hm)
  simp only [← hL, sub_add_cancel] at st
  rw [st]
  have hI : Measurable fun y : E ι => ∫⁻ V, G (V + app L y - t) ∂N (app (b - L * C) s) (b - L * C) := hm.lintegral_prod_right'
  have pos (i) : 0 < v i := (hD i).trans (hv i)
  have hΔ : (diagonal fun i => D i * (v i - D i) / v i).PosSemidef := PosSemidef.diagonal fun i => (div_pos (mul_pos (hD i) (sub_pos.2 (hv i))) (pos i)).le
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [tilt hD hv _ _ hI, lintegral_sum L _ _ hΔ hb' (G := fun V => G (V - t)) (hG.comp (measurable_sub_const t)),
    lintegral_shift _ _ (F := fun V => G (V - t)) (hG.comp (measurable_sub_const t)), lintegral_shift _ _ hG]
  have cov : L * (diagonal fun i => D i * (v i - D i) / v i) * Lᵀ + (b - L * C) = b - Cᵀ * diagonal v⁻¹ * C := by
    have e : diagonal D⁻¹ * (diagonal fun i => D i * (v i - D i) / v i) * diagonal D⁻¹ = diagonal D⁻¹ - diagonal v⁻¹ := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_sub]
      refine congrArg _ (funext fun i => ?_)
      have := pos i; have := hD i
      simp only [Pi.inv_apply]; field_simp
    calc _ = Cᵀ * (diagonal D⁻¹ * (diagonal fun i => D i * (v i - D i) / v i) * diagonal D⁻¹) * C + (b - L * C) := by
          simp only [hL, transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [e, Matrix.mul_sub, Matrix.sub_mul, ← hL]; abel
  have mid : app L (WithLp.toLp 2 fun i => app C s i + D i / v i * (u i - app C s i)) + app (b - L * C) s - t = app (b - Cᵀ * diagonal v⁻¹ * C) s := by
    have e : diagonal D⁻¹ *ᵥ (fun i => app C s i + D i / v i * (u i - app C s i)) =
        diagonal D⁻¹ *ᵥ (C *ᵥ s.ofLp) + diagonal v⁻¹ *ᵥ u.ofLp - diagonal v⁻¹ *ᵥ (C *ᵥ s.ofLp) := by
      funext i
      have := pos i; have := hD i
      simp only [mulVec_diagonal, Pi.inv_apply, Pi.add_apply, Pi.sub_apply]; field_simp; ring
    ext i
    simp only [app, hL, ht, ← mulVec_mulVec, e, sub_mulVec, mulVec_add, mulVec_sub, PiLp.add_apply, PiLp.sub_apply, Pi.add_apply, Pi.sub_apply]
    ring
  rw [cov, ← mid]
  simp only [add_sub_right_comm]
theorem measurable_normal {X : Type} [MeasurableSpace X] {m : X → E ι} (hm : Measurable m) (S : Matrix ι ι ℝ) {G : E ι × X → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun x => ∫⁻ u, G (u, x) ∂N (m x) S := by
  have e (x) : ∫⁻ u, G (u, x) ∂N (m x) S = ∫⁻ u, G (m x + u, x) ∂N 0 S := lintegral_shift _ _ (F := fun u => G (u, x)) (hG.comp measurable_prodMk_right)
  simp_rw [e]
  exact Measurable.lintegral_prod_right' (f := fun p : X × E ι => G (m p.1 + p.2, p.1)) (hG.comp (((hm.comp measurable_fst).add measurable_snd).prodMk measurable_fst))
end SetCounts
