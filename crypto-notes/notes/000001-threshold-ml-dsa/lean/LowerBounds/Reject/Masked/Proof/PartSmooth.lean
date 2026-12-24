import LowerBounds.Reject.Masked.Proof.PartDensity
/-! # A part is the smoothing of the part of the longer vectors -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal InnerProductSpace

namespace PartNorm
variable {α : Type} [Fintype α]

/-- The integrand of a part. -/
def term (K θ θ' : ℝ) (d d' e g : Euc α) (u : ℝ) : ℝ :=
  (⟪e, g⟫_ℝ + u * ⟪e, d⟫_ℝ * (u * ⟪d, g⟫_ℝ + ⟪d', g⟫_ℝ - K) / (1 - θ' - u ^ 2 * θ)) *
    pdf (1 - θ' - u ^ 2 * θ) (u * ⟪d, g⟫_ℝ + ⟪d', g⟫_ℝ - K) / tail K

theorem measurable_term (K θ θ' : ℝ) (d d' e : Euc α) : Measurable fun p : ℝ × Euc α => term K θ θ' d d' e p.2 p.1 := by
  unfold term
  refine (Measurable.mul (by fun_prop) (measurable_pdf.comp (Measurable.prodMk ?_ ?_))).div_const _ <;> fun_prop

theorem var_mem {θ θ' u : ℝ} (h0 : 0 ≤ θ) (h0' : 0 ≤ θ') (hu : u ∈ Set.uIoc (0 : ℝ) 1) :
    1 - θ - θ' ≤ 1 - θ' - u ^ 2 * θ ∧ 1 - θ' - u ^ 2 * θ ≤ 1 := by
  rw [Set.uIoc_of_le zero_le_one] at hu
  have h1 : u ^ 2 ≤ 1 := pow_le_one₀ hu.1.le hu.2
  constructor <;> nlinarith [mul_nonneg (sq_nonneg u) h0]

theorem abs_term_le {θ θ' u : ℝ} (K : ℝ) (h0 : 0 ≤ θ) (h0' : 0 ≤ θ') (h1 : θ + θ' < 1) (hu : u ∈ Set.uIoc (0 : ℝ) 1)
    (d d' e g : Euc α) : |term K θ θ' d d' e g u| ≤
      (|⟪e, g⟫_ℝ| + |⟪e, d⟫_ℝ| / (1 - θ - θ')) * (√(2 * π * (1 - θ - θ')))⁻¹ / tail K := by
  obtain ⟨a1, a2⟩ := var_mem h0 h0' hu
  have hv : 0 < 1 - θ - θ' := by linarith
  have ht : 0 ≤ tail K := measureReal_nonneg
  rw [Set.uIoc_of_le zero_le_one] at hu
  unfold term
  set m := u * ⟪d, g⟫_ℝ + ⟪d', g⟫_ℝ - K
  set v := 1 - θ' - u ^ 2 * θ
  have hv' : 0 < v := hv.trans_le a1
  rw [abs_div, abs_of_nonneg ht]
  refine div_le_div_of_nonneg_right ?_ ht
  have b1 := pdf_le hv a1 m
  have b2 := abs_mul_pdf_le hv a1 a2 m
  have b3 : u * |⟪e, d⟫_ℝ| / v ≤ |⟪e, d⟫_ℝ| / (1 - θ - θ') :=
    div_le_div₀ (abs_nonneg _) (mul_le_of_le_one_left (abs_nonneg _) hu.2) hv a1
  rw [add_mul, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (pdf_nonneg _ _)]; gcongr
  · have : |u * ⟪e, d⟫_ℝ * m / v * pdf v m| = u * |⟪e, d⟫_ℝ| / v * (|m| * pdf v m) := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hu.1, abs_of_pos hv', abs_of_nonneg (pdf_nonneg _ _)]; ring
    rw [this]
    exact mul_le_mul b3 b2 (mul_nonneg (abs_nonneg _) (pdf_nonneg _ _)) (by positivity)

/-- The smoothing of one integrand. -/
theorem mean_term {θ θ' ρ σ u : ℝ} (K : ℝ) {d d' e : Euc α} (g : Euc α) (hρ : 0 < ρ) (hσ : σ ^ 2 = 1 - ρ ^ 2)
    (hv : 0 < 1 - θ' / ρ ^ 2 - u ^ 2 * (θ / ρ ^ 2)) (hd : ‖d‖ ^ 2 = θ) (hd' : ‖d'‖ ^ 2 = θ') (hdd : ⟪d, d'⟫_ℝ = 0)
    (hed : ⟪e, d'⟫_ℝ = 0) :
    ∫ y, term K (θ / ρ ^ 2) (θ' / ρ ^ 2) (ρ⁻¹ • d) (ρ⁻¹ • d') (ρ⁻¹ • e) (ρ • g + σ • y) u ∂normal α =
      term K θ θ' d d' e g u := by
  set v := 1 - θ' / ρ ^ 2 - u ^ 2 * (θ / ρ ^ 2) with hvd
  set m := u * ⟪d, g⟫_ℝ + ⟪d', g⟫_ℝ - K with hm
  set w : Euc α := (σ / ρ) • (u • d + d') with hw
  set e' : Euc α := (σ / ρ) • e with he'
  have n1 : ‖w‖ ^ 2 = σ ^ 2 / ρ ^ 2 * (u ^ 2 * θ + θ') := by
    rw [hw, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real, real_inner_smul_left, hdd, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hd, hd']
    ring
  have n2 : v + ‖w‖ ^ 2 = 1 - θ' - u ^ 2 * θ := by rw [n1, hσ, hvd]; field_simp; ring
  have n3 : ⟪e', w⟫_ℝ = σ ^ 2 / ρ ^ 2 * (u * ⟪e, d⟫_ℝ) := by
    rw [hw, he', real_inner_smul_left, real_inner_smul_right, inner_add_right, real_inner_smul_right, hed]; ring
  have hV : 0 < 1 - θ' - u ^ 2 * θ := n2 ▸ by positivity
  have e1 : ∀ y, term K (θ / ρ ^ 2) (θ' / ρ ^ 2) (ρ⁻¹ • d) (ρ⁻¹ • d') (ρ⁻¹ • e) (ρ • g + σ • y) u =
      ((⟪e, g⟫_ℝ + u * ⟪e, d⟫_ℝ / (ρ ^ 2 * v) * m) * pdf v (m + ⟪w, y⟫_ℝ) + ⟪e', y⟫_ℝ * pdf v (m + ⟪w, y⟫_ℝ) +
        u * ⟪e, d⟫_ℝ / (ρ ^ 2 * v) * (⟪w, y⟫_ℝ * pdf v (m + ⟪w, y⟫_ℝ))) / tail K := fun y => by
    have a : u * ⟪ρ⁻¹ • d, ρ • g + σ • y⟫_ℝ + ⟪ρ⁻¹ • d', ρ • g + σ • y⟫_ℝ - K = m + ⟪w, y⟫_ℝ := by
      simp only [hm, hw, real_inner_smul_left, real_inner_smul_right, inner_add_right, inner_add_left]
      field_simp; ring
    unfold term
    rw [a, ← hvd]
    simp only [he', real_inner_smul_left, real_inner_smul_right, inner_add_right]
    congr 1
    field_simp; ring
  simp_rw [e1]
  rw [integral_div, integral_add (((integrable_pdf hv m w).const_mul _).fun_add (integrable_form_pdf hv m e' w))
      ((integrable_form_pdf hv m w w).const_mul _),
    integral_add ((integrable_pdf hv m w).const_mul _) (integrable_form_pdf hv m e' w), integral_const_mul,
    integral_const_mul, mean_one hv, mean_form hv, mean_self hv, n2, n3, term, ← hm]
  congr 1
  have n4 : ‖w‖ ^ 2 = 1 - θ' - u ^ 2 * θ - v := by linarith
  rw [n4, hσ]
  field_simp; ring

end PartNorm
open PartNorm

theorem partSmooth_holds : PartSmooth := by
  intro α _ K θ θ' ρ d d' e g hρ hρ1 hθ hd hd' hdd hed
  have h0 : 0 ≤ θ / ρ ^ 2 := by rw [← hd]; positivity
  have h0' : 0 ≤ θ' / ρ ^ 2 := by rw [← hd']; positivity
  have h1 : θ / ρ ^ 2 + θ' / ρ ^ 2 < 1 := by rw [← add_div, div_lt_one (by positivity)]; exact hθ
  have hσ : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := sq_sqrt (by nlinarith)
  set σ := √(1 - ρ ^ 2)
  have hi : Integrable (Function.uncurry fun u y =>
      term K (θ / ρ ^ 2) (θ' / ρ ^ 2) (ρ⁻¹ • d) (ρ⁻¹ • d') (ρ⁻¹ • e) (ρ • g + σ • y) u)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod (normal α)) := by
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
      rw [Set.uIoc_of_le zero_le_one]; infer_instance
    have hb : Integrable (fun y => |⟪ρ⁻¹ • e, ρ • g + σ • y⟫_ℝ|) (normal α) := by
      simp_rw [inner_add_right, real_inner_smul_right]
      exact ((integrable_const _).add ((integrable_form _).const_mul _)).abs
    refine Integrable.mono' (((((hb.add (integrable_const (|⟪ρ⁻¹ • e, ρ⁻¹ • d⟫_ℝ| / (1 - θ / ρ ^ 2 - θ' / ρ ^ 2)))).mul_const
      (√(2 * π * (1 - θ / ρ ^ 2 - θ' / ρ ^ 2)))⁻¹).div_const (tail K))).comp_snd _)
      ((measurable_term K _ _ _ _ _).comp (measurable_fst.prodMk (by fun_prop))).aestronglyMeasurable ?_
    have : ∀ᵐ p ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)).prod (normal α), p.1 ∈ Set.uIoc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_uIoc)
    exact this.mono fun p hp => abs_term_le K h0 h0' h1 hp _ _ _ _
  have key : part K θ θ' d d' e g =
      ∫ y, part K (θ / ρ ^ 2) (θ' / ρ ^ 2) (ρ⁻¹ • d) (ρ⁻¹ • d') (ρ⁻¹ • e) (ρ • g + σ • y) ∂normal α := by
    refine Eq.trans ?_ (intervalIntegral_integral_swap hi)
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => (mean_term K g hρ hσ ?_ hd hd' hdd hed).symm)
    linarith [(var_mem h0 h0' hu).1]
  rw [key]
  exact enorm_integral_le_lintegral_enorm _

end LowerBounds.Reject.Masked
