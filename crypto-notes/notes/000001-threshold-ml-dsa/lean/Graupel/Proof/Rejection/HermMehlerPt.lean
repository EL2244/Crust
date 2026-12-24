import Graupel.Proof.Rejection.HermSpec
open Graupel.Rejection.Abstract Mldsa.LawG.HermSpec

open MeasureTheory ProbabilityTheory Finset Complex
open scoped Nat Real

namespace Mldsa.LawG

lemma pt_int_exp' {ρ : ℝ} (hρ : ρ < 1) (x : ℝ) :
    Integrable (fun g : ℝ => Real.exp (ρ * (x ^ 2 + g ^ 2) / 2)) gaussian₁ := by
  rw [gaussian₁, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have hb : 0 < (1 - ρ) / 2 := by linarith
  refine ((integrable_exp_neg_mul_sq hb).const_mul
    ((√(2 * π))⁻¹ * Real.exp (ρ * x ^ 2 / 2))).congr (ae_of_all _ fun g => ?_)
  simp only [toReal_gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

noncomputable def ptA' (x g : ℝ) : ℝ := ‖(x : ℂ) + I * (g : ℝ)‖

lemma ptA_nonneg' (x g : ℝ) : 0 ≤ ptA' x g := norm_nonneg _

lemma ptA_sq' (x g : ℝ) : ptA' x g ^ 2 = x ^ 2 + g ^ 2 := by
  rw [ptA', Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

lemma ptA_cont' (x : ℝ) : Continuous (ptA' x) := by
  unfold ptA'; fun_prop

lemma ptA_int' (x : ℝ) (k : ℕ) : Integrable (fun g => ptA' x g ^ k) gaussian₁ := by
  refine ((pt_int_exp' (ρ := 1 / 2) (by norm_num) x).const_mul ((k ! : ℝ) * Real.exp 1)).mono'
    ((ptA_cont' x).pow k).aestronglyMeasurable (ae_of_all _ fun g => ?_)
  have h0 := ptA_nonneg' x g
  rw [Real.norm_of_nonneg (pow_nonneg h0 k)]
  have h1 := Real.pow_div_factorial_le_exp (ptA' x g) h0 k
  have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hk] at h1
  have h2 : Real.exp (ptA' x g) ≤ Real.exp 1 * Real.exp (1 / 2 * (x ^ 2 + g ^ 2) / 2) := by
    rw [← Real.exp_add, ← ptA_sq']
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg (ptA' x g - 2)]
  calc ptA' x g ^ k ≤ Real.exp (ptA' x g) * k ! := h1
    _ ≤ (Real.exp 1 * Real.exp (1 / 2 * (x ^ 2 + g ^ 2) / 2)) * k ! := by gcongr
    _ = _ := by ring

lemma pt_He_le' (hw : Wick') (k : ℕ) (y : ℝ) : |He' k y| ≤ ∫ g, ptA' y g ^ k ∂gaussian₁ := by
  have : |He' k y| = ‖((He' k y : ℝ) : ℂ)‖ := by simp
  rw [this, hw k y]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp [ptA']

lemma pt_summable' {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (y τ : ℝ) :
    Summable fun k : ℕ => ρ ^ k / (k ! : ℝ) * ((∫ g, ptA' y g ^ k ∂gaussian₁) * ∫ g, ptA' τ g ^ k ∂gaussian₁) := by
  refine summable_of_sum_range_le (c := ∫ z : ℝ × ℝ, Real.exp (ρ * (y ^ 2 + z.1 ^ 2) / 2) *
    Real.exp (ρ * (τ ^ 2 + z.2 ^ 2) / 2) ∂(gaussian₁.prod gaussian₁)) (fun k => ?_) (fun n => ?_)
  · have := integral_nonneg (μ := gaussian₁) (f := fun g => ptA' y g ^ k) fun g => pow_nonneg (ptA_nonneg' y g) k
    have := integral_nonneg (μ := gaussian₁) (f := fun g => ptA' τ g ^ k) fun g => pow_nonneg (ptA_nonneg' τ g) k
    positivity
  · have hi : ∀ k : ℕ, Integrable (fun z : ℝ × ℝ => ρ ^ k / (k ! : ℝ) * (ptA' y z.1 ^ k * ptA' τ z.2 ^ k))
        (gaussian₁.prod gaussian₁) := fun k => ((ptA_int' y k).mul_prod (ptA_int' τ k)).const_mul _
    have he : ∀ k : ℕ, ρ ^ k / (k ! : ℝ) * ((∫ g, ptA' y g ^ k ∂gaussian₁) * ∫ g, ptA' τ g ^ k ∂gaussian₁) =
        ∫ z : ℝ × ℝ, ρ ^ k / (k ! : ℝ) * (ptA' y z.1 ^ k * ptA' τ z.2 ^ k) ∂(gaussian₁.prod gaussian₁) := by
      intro k
      rw [integral_const_mul, integral_prod_mul (fun g => ptA' y g ^ k) (fun g => ptA' τ g ^ k)]
    simp_rw [he]
    rw [← integral_finset_sum _ fun k _ => hi k]
    refine integral_mono (integrable_finset_sum _ fun k _ => hi k)
      ((pt_int_exp' h1 y).mul_prod (pt_int_exp' h1 τ)) fun z => ?_
    have ha := ptA_nonneg' y z.1
    have hb := ptA_nonneg' τ z.2
    have h2 := Real.sum_le_exp_of_nonneg (x := ρ * (ptA' y z.1 * ptA' τ z.2)) (by positivity) n
    simp only
    calc ∑ k ∈ range n, ρ ^ k / (k ! : ℝ) * (ptA' y z.1 ^ k * ptA' τ z.2 ^ k)
        = ∑ k ∈ range n, (ρ * (ptA' y z.1 * ptA' τ z.2)) ^ k / (k ! : ℝ) := by
          refine sum_congr rfl fun k _ => ?_
          rw [mul_pow, mul_pow]; ring
      _ ≤ _ := h2
      _ ≤ _ := by
          rw [← Real.exp_add, ← ptA_sq', ← ptA_sq']
          apply Real.exp_le_exp.2
          nlinarith [mul_nonneg h0 (sq_nonneg (ptA' y z.1 - ptA' τ z.2))]

lemma pt_limit' {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (y τ : ℝ) :
    ∫ g : ℝ, cexp ((ρ * ((τ : ℂ) + I * (g : ℝ))) * y - (ρ * ((τ : ℂ) + I * (g : ℝ))) ^ 2 / 2) ∂gaussian₁
      = (mehler' ρ y τ : ℝ) := by
  have hD : 0 < 1 - ρ ^ 2 := by nlinarith
  rw [gaussian₁, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hb : ((-(1 - ρ ^ 2) / 2 : ℝ) : ℂ).re < 0 := by rw [ofReal_re]; linarith
  have key := integral_cexp_quadratic hb (I * (ρ * y - ρ ^ 2 * τ)) (ρ * τ * y - ρ ^ 2 * τ ^ 2 / 2)
  have hpt : ∀ g : ℝ, gaussianPDFReal 0 1 g •
      cexp ((ρ * ((τ : ℂ) + I * (g : ℝ))) * y - (ρ * ((τ : ℂ) + I * (g : ℝ))) ^ 2 / 2) =
      (((√(2 * π))⁻¹ : ℝ) : ℂ) * cexp (((-(1 - ρ ^ 2) / 2 : ℝ) : ℂ) * (g : ℂ) ^ 2 +
        I * (ρ * y - ρ ^ 2 * τ) * g + (ρ * τ * y - ρ ^ 2 * τ ^ 2 / 2)) := by
    intro g
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Complex.real_smul]
    rw [ofReal_mul, ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    linear_combination (-(ρ : ℂ) ^ 2 * (g : ℂ) ^ 2 / 2) * I_sq
  simp_rw [hpt]
  rw [integral_const_mul, key]
  have hs : ((π : ℂ) / -((-(1 - ρ ^ 2) / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((√(2 * π) * (√(1 - ρ ^ 2))⁻¹ : ℝ) : ℂ) := by
    have e1 : ((π : ℂ) / -((-(1 - ρ ^ 2) / 2 : ℝ) : ℂ)) = (((2 * π) / (1 - ρ ^ 2) : ℝ) : ℂ) := by
      rw [← ofReal_neg, ← ofReal_div]
      congr 1
      field_simp
    have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e1, e2, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
      div_eq_mul_inv]
  have hD' : (1 - (ρ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hD.ne'
  have hx : ((ρ : ℂ) * τ * y - ρ ^ 2 * τ ^ 2 / 2) - (I * (ρ * y - ρ ^ 2 * τ)) ^ 2 /
      (4 * ((-(1 - ρ ^ 2) / 2 : ℝ) : ℂ)) =
      ((-(y - ρ * τ) ^ 2 / (2 * (1 - ρ ^ 2)) + y ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, I_sq]
    field_simp
    ring
  rw [hs, hx, mehler', ← ofReal_exp, ← ofReal_mul, ← ofReal_mul]
  congr 1
  have : √(2 * π) ≠ 0 := by positivity
  field_simp

theorem mehler_of' (hw : Wick') (hg : GenC') : Mehler' := by
  intro ρ y τ h0 h1
  let F : ℕ → ℝ → ℂ := fun k g =>
    ((He' k y : ℝ) : ℂ) * (ρ * ((τ : ℂ) + I * (g : ℝ))) ^ k / (k ! : ℂ)
  have hF : ∀ k g, F k g = (((He' k y * ρ ^ k / k ! : ℝ)) : ℂ) * ((τ : ℂ) + I * (g : ℝ)) ^ k := by
    intro k g; simp only [F]; push_cast; rw [mul_pow]; ring
  have hn : ∀ k g, ‖F k g‖ = |He' k y| * ρ ^ k / k ! * ptA' τ g ^ k := by
    intro k g
    rw [hF, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (pow_nonneg h0 k), Nat.abs_cast, ptA']
  have hint : ∀ k, Integrable (F k) gaussian₁ := by
    intro k
    refine ((ptA_int' τ k).const_mul (|He' k y| * ρ ^ k / k !)).mono' ?_ (ae_of_all _ fun g => (hn k g).le)
    exact Continuous.aestronglyMeasurable (by simp only [F]; fun_prop)
  have hsum : Summable fun k => ∫ g, ‖F k g‖ ∂gaussian₁ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun g => norm_nonneg _) (fun k => ?_)
      (pt_summable' h0 h1 y τ)
    simp_rw [hn]
    rw [integral_const_mul]
    have := integral_nonneg (μ := gaussian₁) (f := fun g => ptA' τ g ^ k) fun g => pow_nonneg (ptA_nonneg' τ g) k
    have h2 := pt_He_le' hw k y
    calc |He' k y| * ρ ^ k / k ! * ∫ g, ptA' τ g ^ k ∂gaussian₁
        ≤ (∫ g, ptA' y g ^ k ∂gaussian₁) * ρ ^ k / k ! * ∫ g, ptA' τ g ^ k ∂gaussian₁ := by gcongr
      _ = _ := by ring
  have hs := hasSum_integral_of_summable_integral_norm hint hsum
  have ht : ∀ g : ℝ, ∑' k, F k g = cexp ((ρ * ((τ : ℂ) + I * (g : ℝ))) * y -
      (ρ * ((τ : ℂ) + I * (g : ℝ))) ^ 2 / 2) := fun g => (hg y _).tsum_eq
  simp_rw [ht] at hs
  rw [pt_limit' h0 h1] at hs
  have hterm : ∀ k, ∫ g, F k g ∂gaussian₁ = ((ρ ^ k * h' k y * h' k τ : ℝ) : ℂ) := by
    intro k
    simp_rw [hF]
    rw [integral_const_mul, ← hw k τ, ← ofReal_mul]
    congr 1
    have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    have hq : √(k ! : ℝ) * √(k ! : ℝ) = k ! := Real.mul_self_sqrt hk.le
    have hp : √(k ! : ℝ) ≠ 0 := by positivity
    unfold h'
    rw [mul_assoc (ρ ^ k), div_mul_div_comm, hq]
    ring
  simp_rw [hterm] at hs
  exact Complex.hasSum_ofReal.1 hs

end Mldsa.LawG
