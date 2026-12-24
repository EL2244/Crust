import LowerBounds.Reject.Masked.Proof.Defs
import LowerBounds.Reject.Gauss.Proof.Tail
/-! # The parts of a difference of averaged weights add up -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real Set
open LowerBounds.Reject.Gauss (phi phi_pos phi_eq hasDerivAt_phi)
open scoped ENNReal NNReal InnerProductSpace

namespace PartSum

theorem tail_pos (t : ℝ) : 0 < tail t := by
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  simp at this

theorem hasDerivAt_tail (t : ℝ) : HasDerivAt tail (-phi t) t := by
  have hc : Continuous phi := continuous_iff_continuousAt.2 fun y => (hasDerivAt_phi y).continuousAt
  have hi : Integrable phi := integrable_gaussianPDFReal 0 1
  have h0 : ∀ t, tail t = ∫ y in Ioi t, phi y := fun t => by
    rw [tail, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _)]
    rfl
  have e : tail = fun s => tail 0 - ∫ y in (0 : ℝ)..s, phi y := funext fun s => by
    rw [h0, h0, ← intervalIntegral.integral_Ioi_sub_Ioi' hi.integrableOn hi.integrableOn]
    ring
  rw [e]
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub _

/-- A centred normal density in terms of the standard one. -/
theorem pdf_eq {v : ℝ} (hv : 0 < v) (m : ℝ) : gaussianPDFReal 0 v.toNNReal m = phi (m / √v) / √v := by
  rw [phi_eq, gaussianPDFReal, Real.coe_toNNReal _ hv.le, sqrt_mul' _ hv.le, div_pow, sq_sqrt hv.le, sub_zero,
    show -(m ^ 2 / v) / 2 = -m ^ 2 / (2 * v) by ring]
  field_simp

theorem phi_le (x : ℝ) : phi x ≤ 1 ∧ |x| * phi x ≤ 1 := by
  have h1 : (√(2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith [pi_gt_three]))
  have h2 : exp (-x ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  have h3 : |x| * exp (-x ^ 2 / 2) ≤ 1 := by
    rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    nlinarith [add_one_le_exp (x ^ 2 / 2), sq_abs x, sq_nonneg (|x| - 1)]
  rw [phi_eq]
  exact ⟨mul_le_one₀ h1 (exp_pos _).le h2, by
    rw [mul_left_comm]; exact mul_le_one₀ h1 (by positivity) h3⟩

/-- The density and its slope are bounded. -/
theorem pdf_le {v v₀ : ℝ} (h0 : 0 < v₀) (h : v₀ ≤ v) (h1 : v ≤ 1) (m : ℝ) :
    gaussianPDFReal 0 v.toNNReal m ≤ 1 / v₀ ∧ |m / v * gaussianPDFReal 0 v.toNNReal m| ≤ 1 / v₀ := by
  have hv : 0 < v := h0.trans_le h
  have hs : 0 < √v := sqrt_pos.2 hv
  have hle : v ≤ √v := (le_sqrt hv.le hv.le).2 (by nlinarith)
  obtain ⟨a, b⟩ := phi_le (m / √v)
  rw [pdf_eq hv]
  refine ⟨div_le_div₀ zero_le_one a h0 (h.trans hle), ?_⟩
  have e : m / v * (phi (m / √v) / √v) = m / √v * phi (m / √v) / v := by field_simp
  rw [e, abs_div, abs_mul, abs_of_pos (phi_pos _), abs_of_pos hv]
  exact div_le_div₀ zero_le_one b h0 h

/-- The integrand of a part, as a function of the four products that it reads. -/
def ker (K θ θ' a c t t' u : ℝ) : ℝ :=
  (a + u * c * (u * t + t' - K) / (1 - θ' - u ^ 2 * θ)) *
    gaussianPDFReal 0 (1 - θ' - u ^ 2 * θ).toNNReal (u * t + t' - K) / tail K

theorem part_eq {α : Type} [Fintype α] (K θ θ' : ℝ) (d d' e g : Euc α) :
    part K θ θ' d d' e g = ∫ u in Ioc (0 : ℝ) 1, ker K θ θ' ⟪e, g⟫_ℝ ⟪e, d⟫_ℝ ⟪d, g⟫_ℝ ⟪d', g⟫_ℝ u :=
  intervalIntegral.integral_of_le zero_le_one

theorem measurable_ker {X : Type*} [MeasurableSpace X] (K θ θ' : ℝ) {a c t t' u : X → ℝ} (ha : Measurable a)
    (hc : Measurable c) (ht : Measurable t) (ht' : Measurable t') (hu : Measurable u) :
    Measurable fun x => ker K θ θ' (a x) (c x) (t x) (t' x) (u x) := by
  simp only [ker, gaussianPDFReal, Real.coe_toNNReal']
  fun_prop

theorem room {θ θ' u : ℝ} (h : 0 ≤ θ) (h' : 0 ≤ θ') (hu : u ∈ Icc (0 : ℝ) 1) :
    1 - (θ + θ') ≤ 1 - θ' - u ^ 2 * θ ∧ 1 - θ' - u ^ 2 * θ ≤ 1 := by
  have : u ^ 2 ≤ 1 := pow_le_one₀ hu.1 hu.2
  exact ⟨by nlinarith, by nlinarith [mul_nonneg (sq_nonneg u) h]⟩

theorem abs_ker_le {θ θ' u : ℝ} (h : 0 ≤ θ) (h' : 0 ≤ θ') (h1 : θ + θ' < 1) (hu : u ∈ Icc (0 : ℝ) 1) (K a c t t' : ℝ) :
    |ker K θ θ' a c t t' u| ≤ (|a| + |c|) * (1 / (1 - (θ + θ')) / tail K) := by
  obtain ⟨r1, r2⟩ := room h h' hu
  obtain ⟨b1, b2⟩ := pdf_le (sub_pos.2 h1) r1 r2 (u * t + t' - K)
  rw [ker, abs_div, abs_of_pos (tail_pos K), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (tail_pos K).le
  rw [add_mul, add_mul, mul_div_assoc (u * c), mul_assoc (u * c)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left b1 (abs_nonneg _)
  · rw [abs_mul, abs_mul, abs_of_nonneg hu.1]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hu.2) b2 (abs_nonneg _) (abs_nonneg _)

theorem integrableOn_ker {θ θ' : ℝ} (h : 0 ≤ θ) (h' : 0 ≤ θ') (h1 : θ + θ' < 1) (K a c t t' : ℝ) :
    IntegrableOn (ker K θ θ' a c t t') (Ioc 0 1) :=
  Integrable.of_bound (measurable_ker K θ θ' measurable_const measurable_const measurable_const measurable_const
    measurable_id).aestronglyMeasurable _
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu => abs_ker_le h h' h1 (Ioc_subset_Icc_self hu) K a c t t')

/-- Along `d` itself, the integrand is the slope of the averaged weight. -/
theorem hasDerivAt_cut {θ θ' u : ℝ} (hv : 0 < 1 - θ' - u ^ 2 * θ) (K t t' : ℝ) :
    HasDerivAt (fun u => tail ((K - (u * t + t')) / √(1 - θ' - u ^ 2 * θ)) / tail K) (ker K θ θ' t θ t t' u) u := by
  have hs : 0 < √(1 - θ' - u ^ 2 * θ) := sqrt_pos.2 hv
  have d1 : HasDerivAt (fun u : ℝ => K - (u * t + t')) (-t) u := by
    simpa using (((hasDerivAt_id u).mul_const t).add_const t').const_sub K
  have d2 : HasDerivAt (fun u : ℝ => 1 - θ' - u ^ 2 * θ) (-(2 * u * θ)) u := by
    simpa using ((hasDerivAt_pow 2 u).mul_const θ).const_sub (1 - θ')
  have d3 := ((hasDerivAt_tail _).comp u (d1.div (d2.sqrt hv.ne') hs.ne')).div_const (tail K)
  refine HasDerivAt.congr_deriv d3 ?_
  have e : phi ((K - (u * t + t')) / √(1 - θ' - u ^ 2 * θ)) = phi ((u * t + t' - K) / √(1 - θ' - u ^ 2 * θ)) := by
    rw [phi_eq, phi_eq]; congr 2; ring
  rw [ker, pdf_eq hv]
  simp only [Pi.div_apply, e]
  have q := sq_sqrt hv.le
  generalize √(1 - θ' - u ^ 2 * θ) = s at hs q ⊢
  rw [← q]
  have := (tail_pos K).ne'
  field_simp
  ring

end PartSum
open PartSum

theorem partSum_holds : PartSum := by
  intro α _ K θ θ' h h' h1
  refine ⟨?_, fun ι s e d d' g => ?_, fun d d' g hd => ?_⟩
  · simp only [part_eq]
    refine (StronglyMeasurable.integral_prod_right (f := fun (p : Euc α × Euc α × Euc α × Euc α) (u : ℝ) =>
      ker K θ θ' ⟪p.2.2.1, p.2.2.2⟫_ℝ ⟪p.2.2.1, p.1⟫_ℝ ⟪p.1, p.2.2.2⟫_ℝ ⟪p.2.1, p.2.2.2⟫_ℝ u) ?_).measurable
    exact (measurable_ker K θ θ' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) measurable_snd).stronglyMeasurable
  · simp only [part_eq]
    rw [← integral_finsetSum _ fun J _ => integrableOn_ker h h' h1 K _ _ _ _]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [ker, sum_inner, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
  · have hi := integrableOn_ker h h' h1 K ⟪d, g⟫_ℝ θ ⟪d, g⟫_ℝ ⟪d', g⟫_ℝ
    rw [part_eq, real_inner_self_eq_norm_sq, hd, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hasDerivAt_cut
        ((sub_pos.2 h1).trans_le (room h h' (by rwa [uIcc_of_le zero_le_one] at hu)).1) K _ _)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi)]
    simp only [cut]
    congr 4 <;> ring_nf

end LowerBounds.Reject.Masked
