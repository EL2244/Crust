import Graupel.Proof.Rejection.HermAlg
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Finset Filter Topology Real
open scoped Nat NNReal ENNReal

namespace Mldsa.LawG

lemma mh_one_sub_sq_pos {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : 0 < 1 - ρ ^ 2 := by nlinarith

theorem herm_mehlerbdd : HermSpec.MehlerBdd := by
  intro ρ y τ h0 h1
  have hv := mh_one_sub_sq_pos h0 h1
  have hs : 0 < (√(1 - ρ ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hv)
  refine ⟨mul_pos hs (Real.exp_pos _), mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hs.le⟩
  have : -(y - ρ * τ) ^ 2 / (2 * (1 - ρ ^ 2)) ≤ τ ^ 2 / 2 - y ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (τ - ρ * y)]
  linarith

lemma mh_continuous_mehler (ρ τ : ℝ) : Continuous fun y => mehler' ρ y τ := by
  unfold mehler'; fun_prop

lemma pdf_mul_mehler {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (τ y : ℝ) :
    gaussianPDFReal 0 1 y * mehler' ρ y τ
      = gaussianPDFReal (ρ * τ) (NNReal.mk (1 - ρ ^ 2) (mh_one_sub_sq_pos h0 h1).le) y := by
  have hv := mh_one_sub_sq_pos h0 h1
  simp only [gaussianPDFReal, mehler', NNReal.coe_one, NNReal.coe_mk, mul_one, sub_zero]
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 * π), mul_inv, mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

lemma integral_mehler_mul {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (τ : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ y, mehler' ρ y τ * f y ∂gaussian₁ = ∫ g, f (ρ * τ + √(1 - ρ ^ 2) * g) ∂gaussian₁ := by
  have hv := mh_one_sub_sq_pos h0 h1
  have hne : (NNReal.mk (1 - ρ ^ 2) hv.le) ≠ 0 := fun h => hv.ne' (congrArg NNReal.toReal h)
  have hmap : gaussian₁.map (fun g => ρ * τ + √(1 - ρ ^ 2) * g)
      = gaussianReal (ρ * τ) (NNReal.mk (1 - ρ ^ 2) hv.le) := by
    have : (fun g : ℝ => ρ * τ + √(1 - ρ ^ 2) * g)
        = (fun g => ρ * τ + g) ∘ (fun g => √(1 - ρ ^ 2) * g) := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt hv.le]
  rw [← integral_map (f := f) (by fun_prop) hf.aestronglyMeasurable, hmap,
    integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul hne]
  congr 1; funext y
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, pdf_mul_mehler h0 h1]

noncomputable def mh_HeAff (μ σ : ℝ) (k : ℕ) : Polynomial ℝ :=
  ((Polynomial.hermite k).map (algebraMap ℤ ℝ)).comp (Polynomial.C μ + Polynomial.C σ * Polynomial.X)

lemma mh_HeAff_eval (μ σ : ℝ) (k : ℕ) (x : ℝ) : (mh_HeAff μ σ k).eval x = He' k (μ + σ * x) := by
  rw [mh_HeAff, He', Polynomial.eval_comp, Polynomial.eval_map_algebraMap]
  simp

lemma mh_HeAff_deriv (μ σ : ℝ) (k : ℕ) (x : ℝ) :
    (mh_HeAff μ σ (k + 1)).derivative.eval x = (k + 1 : ℝ) * He' k (μ + σ * x) * σ := by
  have h1 := (mh_HeAff μ σ (k + 1)).hasDerivAt x
  have h2 : HasDerivAt (fun x => He' (k + 1) (μ + σ * x)) ((k + 1 : ℝ) * He' k (μ + σ * x) * σ) x := by
    have hl : HasDerivAt (fun x => μ + σ * x) σ x := by
      simpa using ((hasDerivAt_id x).const_mul σ).const_add μ
    exact (herm_deriv k (μ + σ * x)).comp x hl
  simp only [mh_HeAff_eval] at h1
  exact h1.unique h2

lemma mh_continuous_He (k : ℕ) : Continuous (He' k) := by
  have : He' k = fun x => (mh_HeAff 0 1 k).eval x := by funext x; simp [mh_HeAff_eval]
  rw [this]; exact Polynomial.continuous _

lemma mh_continuous_h (k : ℕ) : Continuous (h' k) := (mh_continuous_He k).div_const _

lemma integral_He_aff (hS : HermSpec.Stein) (hP : HermSpec.PolyMem) (ρ τ σ : ℝ)
    (hσ : σ ^ 2 = 1 - ρ ^ 2) (k : ℕ) :
    ∫ g, He' k (ρ * τ + σ * g) ∂gaussian₁ = ρ ^ k * He' k τ := by
  have hint : ∀ P : Polynomial ℝ, Integrable (fun x => P.eval x) gaussian₁ := fun P =>
    memLp_one_iff_integrable.1 (by simpa using hP P 1)
  have hI : ∀ k, Integrable (fun g => He' k (ρ * τ + σ * g)) gaussian₁ := fun k => by
    simpa only [mh_HeAff_eval] using hint (mh_HeAff (ρ * τ) σ k)
  have hX : ∀ k, Integrable (fun g => g * He' k (ρ * τ + σ * g)) gaussian₁ := fun k => by
    have := hint (Polynomial.X * mh_HeAff (ρ * τ) σ k)
    refine this.congr (ae_of_all _ fun x => ?_)
    show Polynomial.eval x _ = _
    rw [Polynomial.eval_mul, Polynomial.eval_X, mh_HeAff_eval]
  have hst : ∀ k, ∫ g, g * He' (k + 1) (ρ * τ + σ * g) ∂gaussian₁
      = (k + 1 : ℝ) * σ * ∫ g, He' k (ρ * τ + σ * g) ∂gaussian₁ := fun k => by
    have := hS 0 (mh_HeAff (ρ * τ) σ (k + 1))
    simp only [zero_add, He_one', He_zero', mh_HeAff_eval, mh_HeAff_deriv, one_mul] at this
    rw [this, ← integral_const_mul]
    congr 1; funext g; ring
  induction k using Nat.twoStepInduction with
  | zero => simp [He_zero']
  | one =>
    have h0 := hS 0 1
    simp only [zero_add, He_one', He_zero', Polynomial.eval_one, mul_one, Polynomial.derivative_one,
      Polynomial.eval_zero, mul_zero, integral_zero] at h0
    have hx : Integrable (fun g : ℝ => g) gaussian₁ := by simpa using hint Polynomial.X
    simp only [He_one']
    rw [integral_add (integrable_const _) (hx.const_mul σ), integral_const_mul σ, h0]
    simp
  | more n h0 h1 =>
    have : (fun g => He' (n + 2) (ρ * τ + σ * g)) = fun g =>
        (ρ * τ * He' (n + 1) (ρ * τ + σ * g) + σ * (g * He' (n + 1) (ρ * τ + σ * g)))
          - (n + 1 : ℝ) * He' n (ρ * τ + σ * g) := by
      funext g; rw [He_succ_succ']; ring
    have hA : Integrable (fun g => ρ * τ * He' (n + 1) (ρ * τ + σ * g)
        + σ * (g * He' (n + 1) (ρ * τ + σ * g))) gaussian₁ := ((hI _).const_mul _).add ((hX _).const_mul _)
    rw [this, integral_sub hA ((hI _).const_mul _),
      integral_add ((hI _).const_mul _) ((hX _).const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, hst, h0, h1, He_succ_succ']
    have : σ * ((n + 1 : ℝ) * σ * (ρ ^ n * He' n τ)) = σ ^ 2 * ((n + 1 : ℝ) * (ρ ^ n * He' n τ)) := by
      ring
    rw [this, hσ]; ring

theorem mehlerint_of (hS : HermSpec.Stein) (hP : HermSpec.PolyMem) : HermSpec.MehlerInt := by
  intro ρ τ k h0 h1
  rw [integral_mehler_mul h0 h1 τ (mh_continuous_h k)]
  simp only [h']
  rw [integral_div, integral_He_aff hS hP ρ τ _ (Real.sq_sqrt (mh_one_sub_sq_pos h0 h1).le)]
  ring

lemma integral_mehler_sq {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (τ : ℝ) :
    ∫ y, mehler' ρ y τ ^ 2 ∂gaussian₁ = mehler' (ρ ^ 2) τ τ := by
  have hv := mh_one_sub_sq_pos h0 h1
  have hu : 0 < 1 + ρ ^ 2 := by positivity
  have hw : 0 < (1 - ρ ^ 2) / (1 + ρ ^ 2) := div_pos hv hu
  have hne : (NNReal.mk ((1 - ρ ^ 2) / (1 + ρ ^ 2)) hw.le) ≠ 0 :=
    fun h => hw.ne' (congrArg NNReal.toReal h)
  have key : ∀ y, gaussianPDFReal 0 1 y • mehler' ρ y τ ^ 2 = mehler' (ρ ^ 2) τ τ *
      gaussianPDFReal (2 * ρ * τ / (1 + ρ ^ 2)) (NNReal.mk ((1 - ρ ^ 2) / (1 + ρ ^ 2)) hw.le) y := by
    intro y
    simp only [gaussianPDFReal, mehler', NNReal.coe_one, NNReal.coe_mk, mul_one, sub_zero, smul_eq_mul]
    have e4 : 1 - (ρ ^ 2) ^ 2 = (1 - ρ ^ 2) * (1 + ρ ^ 2) := by ring
    have ha : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 hv
    have hb : 0 < √(1 + ρ ^ 2) := Real.sqrt_pos.2 hu
    have hc : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    rw [e4, Real.sqrt_mul hv.le, Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 * π), Real.sqrt_div hv.le,
      mul_pow, ← Real.exp_nat_mul, mul_mul_mul_comm, ← Real.exp_add, mul_mul_mul_comm,
      ← Real.exp_add]
    congr 1
    · field_simp
    · congr 1
      have := hv.ne'
      have := hu.ne'
      push_cast
      field_simp
      ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [key]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hne, mul_one]

lemma mh_memLp_mehler {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (τ : ℝ) (p : ℝ≥0∞) :
    MemLp (fun y => mehler' ρ y τ) p gaussian₁ :=
  MemLp.of_bound (mh_continuous_mehler ρ τ).aestronglyMeasurable
    ((√(1 - ρ ^ 2))⁻¹ * Real.exp (τ ^ 2 / 2)) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (herm_mehlerbdd ρ y τ h0 h1).1]
      exact (herm_mehlerbdd ρ y τ h0 h1).2)

lemma mh_integral_sub_sum_sq (hO : HermSpec.Ortho) (hM : HermSpec.HMem) {f : ℝ → ℝ}
    (hf : MemLp f 2 gaussian₁) (a : ℕ → ℝ) (ha : ∀ k, ∫ y, f y * h' k y ∂gaussian₁ = a k) (n : ℕ) :
    ∫ y, (f y - ∑ k ∈ range n, a k * h' k y) ^ 2 ∂gaussian₁
      = ∫ y, f y ^ 2 ∂gaussian₁ - ∑ k ∈ range n, a k ^ 2 := by
  have hh : ∀ k, MemLp (h' k) 2 gaussian₁ := fun k => by simpa using (hM k 2).2
  have i1 : Integrable (fun y => f y ^ 2) gaussian₁ := hf.integrable_sq
  have i2 : ∀ k, Integrable (fun y => f y * h' k y) gaussian₁ := fun k => hf.integrable_mul (hh k)
  have i3 : ∀ j k, Integrable (fun y => h' j y * h' k y) gaussian₁ := fun j k => (hh j).integrable_mul (hh k)
  have e : (fun y => (f y - ∑ k ∈ range n, a k * h' k y) ^ 2) = fun y =>
      (f y ^ 2 - ∑ k ∈ range n, 2 * a k * (f y * h' k y))
        + ∑ j ∈ range n, ∑ k ∈ range n, a j * a k * (h' j y * h' k y) := by
    funext y
    have s1 : ∑ k ∈ range n, 2 * a k * (f y * h' k y) = 2 * f y * ∑ k ∈ range n, a k * h' k y := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    have s2 : ∑ j ∈ range n, ∑ k ∈ range n, a j * a k * (h' j y * h' k y)
        = (∑ k ∈ range n, a k * h' k y) ^ 2 := by
      rw [sq, sum_mul_sum]; exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    rw [s1, s2]; ring
  have j2 : Integrable (fun y => ∑ k ∈ range n, 2 * a k * (f y * h' k y)) gaussian₁ :=
    integrable_finsetSum _ fun k _ => (i2 k).const_mul _
  have j3 : ∀ j, Integrable (fun y => ∑ k ∈ range n, a j * a k * (h' j y * h' k y)) gaussian₁ := fun j =>
    integrable_finsetSum _ fun k _ => (i3 j k).const_mul _
  have j1 : Integrable (fun y => f y ^ 2 - ∑ k ∈ range n, 2 * a k * (f y * h' k y)) gaussian₁ := i1.sub j2
  rw [e, integral_add j1 (integrable_finsetSum _ fun j _ => j3 j), integral_sub i1 j2,
    integral_finset_sum _ fun k _ => (i2 k).const_mul _, integral_finset_sum _ fun j _ => j3 j]
  have t3 : ∀ j ∈ range n, ∫ y, ∑ k ∈ range n, a j * a k * (h' j y * h' k y) ∂gaussian₁ = a j ^ 2 := by
    intro j hj
    rw [integral_finset_sum _ fun k _ => (i3 j k).const_mul _]
    simp only [integral_const_mul, hO j, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, if_pos hj, sq]
  rw [sum_congr rfl t3]
  simp only [integral_const_mul, ha]
  have : ∑ k ∈ range n, 2 * a k * a k = 2 * ∑ k ∈ range n, a k ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [this]; ring

theorem mehlerl2_of (h1 : HermSpec.Mehler') (h2 : HermSpec.MehlerInt) (hO : HermSpec.Ortho)
    (hM : HermSpec.HMem) : HermSpec.MehlerL2 := by
  intro ρ τ r0 r1
  refine ⟨mh_memLp_mehler r0 r1 τ 2, ?_⟩
  have e : ∀ n, ∫ y, (mehler' ρ y τ - ∑ k ∈ range n, ρ ^ k * h' k y * h' k τ) ^ 2 ∂gaussian₁
      = mehler' (ρ ^ 2) τ τ - ∑ k ∈ range n, (ρ ^ 2) ^ k * h' k τ * h' k τ := by
    intro n
    have := mh_integral_sub_sum_sq hO hM (mh_memLp_mehler r0 r1 τ 2) (fun k => ρ ^ k * h' k τ)
      (fun k => h2 ρ τ k r0 r1) n
    rw [integral_mehler_sq r0 r1] at this
    have s1 : ∀ y, ∑ k ∈ range n, ρ ^ k * h' k y * h' k τ = ∑ k ∈ range n, ρ ^ k * h' k τ * h' k y :=
      fun y => sum_congr rfl fun k _ => by ring
    simp only [s1]
    rw [this]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  simp only [e]
  have hs := (h1 (ρ ^ 2) τ τ (by positivity) (by nlinarith)).tendsto_sum_nat
  have := hs.const_sub (mehler' (ρ ^ 2) τ τ)
  simpa using this

end Mldsa.LawG
