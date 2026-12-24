import MoulinTracked.Proof.Lines35.QuadTrace

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Lay

open Moulin.Proof.Renyi MoulinTracked.Proof.Lines35.Quad

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section signs
variable {F : (ι → ℝ) → ℝ}

lemma step_aff (hm : Measurable F) (h : ∀ x i, ∃ A B : ℝ, ∀ z, F (Function.update x i z) = A + B * z) {s : Finset ι} {i : ι}
    (hi : i ∉ s) : ∑ ζ, ∫⁻ g, ENNReal.ofReal (Real.exp (F (mix s ζ g))) ∂γ ι ≤
      ∑ ζ, ∫⁻ g, ENNReal.ofReal (Real.exp (F (mix (insert i s) ζ g))) ∂γ ι := by
  let f : (ι → Bool) ≃ (ι → Bool) := Function.Involutive.toPerm (fun ζ => Function.update ζ i (!ζ i)) fun ζ => by simp
  have m : ∀ s ζ, Measurable fun g => ENNReal.ofReal (Real.exp (F (mix s ζ g))) := fun s ζ =>
    (Real.measurable_exp.comp (hm.comp (meas_mix s ζ))).ennreal_ofReal
  have e1 : ∀ ζ, ∫⁻ g, ENNReal.ofReal (Real.exp (F (mix (insert i s) ζ g))) ∂γ ι =
      ∫⁻ g, ∫⁻ z, ENNReal.ofReal (Real.exp (F (Function.update (mix s ζ g) i z))) ∂γ1 ∂γ ι := fun ζ => by
    have hr := Signs.Ora.pi_resample (I := ι) γ1 i
    conv_lhs => rw [γ, ← hr]
    rw [lintegral_map (m _ ζ) measurable_update', lintegral_prod
      (fun p : (ι → ℝ) × ℝ => ENNReal.ofReal (Real.exp (F (mix (insert i s) ζ (Function.update p.1 i p.2)))))
      ((m _ ζ).comp measurable_update').aemeasurable]
    refine lintegral_congr fun g => lintegral_congr fun z => congrArg (fun x => ENNReal.ofReal (Real.exp (F x))) (funext fun j => ?_)
    by_cases h : j = i
    · subst h; simp [mix]
    · simp [mix, h]
  refine (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).1 ?_
  rw [two_mul]
  conv_lhs => arg 1; rw [← f.sum_comp]
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun ζ _ => ?_
  rw [e1, ← lintegral_add_left (m _ _), ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun g => ?_
  have a1 : mix s ζ g = Function.update (mix s ζ g) i (sgn ζ i) := by
    rw [eq_comm, Function.update_eq_self_iff]; simp [mix, hi]
  have a2 : mix s (f ζ) g = Function.update (mix s ζ g) i (-sgn ζ i) := by
    show mix s (Function.update ζ i (!ζ i)) g = _
    funext j; by_cases h : j = i
    · subst h; simp only [mix, hi, if_false, Function.update_self, sgn]
      cases ζ j <;> simp
    · simp [mix, h, sgn]
  obtain ⟨A, B, u⟩ := h (mix s ζ g) i
  have key := one_step A B (sgn ζ i) (by unfold sgn; split <;> norm_num)
  simp only [u]
  rw [a2, u, add_comm]
  conv_lhs => arg 1; rw [a1, u]
  exact key

theorem signs_aff (hm : Measurable F) (h : ∀ x i, ∃ A B : ℝ, ∀ z, F (Function.update x i z) = A + B * z) :
    ∑ ζ : ι → Bool, ENNReal.ofReal (Real.exp (F (sgn ζ))) ≤
      2 ^ Fintype.card ι * ∫⁻ g, ENNReal.ofReal (Real.exp (F g)) ∂γ ι := by
  have h : ∀ s : Finset ι, ∑ ζ : ι → Bool, ENNReal.ofReal (Real.exp (F (sgn ζ))) ≤
      ∑ ζ, ∫⁻ g, ENNReal.ofReal (Real.exp (F (mix s ζ g))) ∂γ ι := fun s => by
    induction s using Finset.induction_on with
    | empty => exact le_of_eq (sum_congr rfl fun ζ _ => by simp [show ∀ g, mix ∅ ζ g = sgn ζ from fun g => by funext; simp [mix]])
    | insert i s hi ih => exact ih.trans (step_aff hm h hi)
  refine (h univ).trans (le_of_eq ?_)
  simp [show ∀ (ζ : ι → Bool) g, mix univ ζ g = g from fun ζ g => by funext; simp [mix]]

end signs

lemma gauss_lin {a : ℝ} (ha : 2 * a < 1) (b : ℝ) : Integrable (fun z => Real.exp (a * z ^ 2 + b * z)) γ1 ∧
    ∫ z, Real.exp (a * z ^ 2 + b * z) ∂γ1 = Real.exp (-(Real.log (1 - 2 * a) / 2) + b ^ 2 / (1 - 2 * a) / 2) := by
  have hb : 0 < 1 / 2 - a := by linarith
  have h1 : 1 - 2 * a ≠ 0 := by linarith
  have e : ∀ z, gaussianPDFReal 0 1 z * Real.exp (a * z ^ 2 + b * z) = (√(2 * Real.pi))⁻¹ * Real.exp (b ^ 2 / (1 - 2 * a) / 2) *
      Real.exp (-(1 / 2 - a) * (z - b / (1 - 2 * a)) ^ 2) := fun z => by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; field_simp; ring
  constructor
  · rw [γ1, gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul, e]
    exact ((integrable_exp_neg_mul_sq hb).comp_sub_right _).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, e]
    rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun z => Real.exp (-(1 / 2 - a) * z ^ 2)),
      integral_gaussian, mul_right_comm, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
      show (2 * Real.pi)⁻¹ * (Real.pi / (1 / 2 - a)) = (1 - 2 * a)⁻¹ by
        have : 1 - a * 2 ≠ 0 := by linarith
        field_simp,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos (inv_pos.2 (by linarith)), Real.log_inv, ← Real.exp_add]
    congr 1; ring

lemma log_le' {x b : ℝ} (hx : x ≤ b) (h0 : 0 ≤ b) (hb : b < 1) (N : ℕ) :
    -(Real.log (1 - x) / 2) ≤ x / 2 + x ^ 2 / 4 + x ^ 3 / 6 + c4 b N * x ^ 4 := by
  rcases le_total 0 x with h | h
  · exact log_le (by rwa [abs_of_nonneg h]) hb N
  obtain ⟨y, rfl⟩ : ∃ y, x = -y := ⟨-x, by ring⟩
  have y0 : 0 ≤ y := by linarith
  have h1 := sum_le_hasSum (range 2) (fun k _ => by positivity) (Real.hasSum_log_one_add y0)
  have h2 : y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4 ≤ 2 * (y / (y + 2)) + 2 / 3 * (y / (y + 2)) ^ 3 := by
    have e : 2 * (y / (y + 2)) + 2 / 3 * (y / (y + 2)) ^ 3 - (y - y ^ 2 / 2 + y ^ 3 / 3 - y ^ 4 / 4) =
        (3 / 2 * y ^ 5 + 7 / 6 * y ^ 6 + 1 / 4 * y ^ 7) / (y + 2) ^ 3 := by field_simp; ring
    have : 0 ≤ (3 / 2 * y ^ 5 + 7 / 6 * y ^ 6 + 1 / 4 * y ^ 7) / (y + 2) ^ 3 := by positivity
    linarith
  have h3 : 1 / 8 ≤ c4 b N := by
    have p : 0 < 1 - b := by linarith
    unfold c4
    rcases N with _ | N
    · have : 1 ≤ 1 / (1 - b) := by rw [le_div_iff₀ p]; linarith
      simp only [range_zero, sum_empty, pow_zero]; linarith
    · have a1 : 0 ≤ ∑ i ∈ range N, b ^ (i + 1) / (((i + 1 : ℕ) : ℝ) + 4) := sum_nonneg fun _ _ => by positivity
      have a2 : 0 ≤ b ^ (N + 1) / (1 - b) := by positivity
      rw [sum_range_succ']; norm_num at a1 ⊢; linarith
  simp only [sum_range_succ, range_zero, sum_empty] at h1
  norm_num at h1
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ y ^ 4 by positivity)
  rw [sub_neg_eq_add]
  nlinarith

variable {M : Matrix ι ι ℝ}

theorem gauss_le (hs : Mᵀ = M) {g : ι → ℝ} {N μ t b α T1 T2 T3 T4 : ℝ} (hN : g ⬝ᵥ g = N) (N0 : 0 < N)
    (hq : ∀ z, qf M z ≤ μ * (z ⬝ᵥ z - (g ⬝ᵥ z) ^ 2 / N)) (μ0 : 0 ≤ μ) (ht : 0 ≤ t) (hb : 2 * t * μ ≤ b) (hb1 : b < 1) (n : ℕ)
    (h1 : M.trace ≤ T1) (h2 : (M ^ 2).trace ≤ T2) (h3 : (M ^ 3).trace ≤ T3) (h4 : (M ^ 4).trace ≤ T4) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (t * qf M z + α * (g ⬝ᵥ z))) ∂γ ι ≤ ENNReal.ofReal (Real.exp
      (t * T1 + t ^ 2 * T2 + (2 * t) ^ 3 * T3 / 6 + c4 b n * (2 * t) ^ 4 * T4 + N * α ^ 2 / 2)) := by
  have hH : M.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hs]
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  set ν := hH.eigenvalues
  have hU : U * Uᵀ = 1 := by
    have := hH.eigenvectorUnitary.2.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hJ : M = U * diagonal ν * Uᵀ := by
    have := hH.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hU' : Uᵀ * U = 1 := mul_eq_one_comm.1 hU
  clear_value ν U
  set a := Uᵀ *ᵥ g with ha
  have d1 : ∀ x y, (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU', one_mulVec]
  have d2 : ∀ y, g ⬝ᵥ U *ᵥ y = a ⬝ᵥ y := fun y => by rw [dotProduct_mulVec, ← mulVec_transpose]
  have d3 : ∀ y, qf M (U *ᵥ y) = ∑ i, ν i * y i ^ 2 := fun y => by
    rw [qf, hJ, mulVec_mulVec, Matrix.mul_assoc, hU', Matrix.mul_one, ← mulVec_mulVec, d1]
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  have d4 : a ⬝ᵥ a = N := by rw [← d2, ha, mulVec_mulVec, hU, one_mulVec, hN]
  have hq' : ∀ y, ∑ i, ν i * y i ^ 2 ≤ μ * (y ⬝ᵥ y - (a ⬝ᵥ y) ^ 2 / N) := fun y => by rw [← d3, ← d1 y y, ← d2]; exact hq _
  have b0 : 0 ≤ b := le_trans (by positivity) hb
  have hν : ∀ i, 2 * (t * ν i) ≤ b := fun i => by
    have := hq' (Pi.single i 1)
    rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at this
    simp only [Pi.single_eq_same, one_pow, mul_one, dotProduct_single] at this
    have h5 : 0 ≤ μ * (a i ^ 2 / N) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show ν i ≤ μ by linarith) ht]
  have p : ∀ i, 0 < 1 - 2 * (t * ν i) := fun i => by linarith [hν i]
  have hX : ∑ i, a i ^ 2 / (1 - 2 * (t * ν i)) ≤ N := by
    set X := ∑ i, a i ^ 2 / (1 - 2 * (t * ν i))
    let y : ι → ℝ := fun i => a i / (1 - 2 * (t * ν i))
    have e1 : a ⬝ᵥ y = X := sum_congr rfl fun i _ => by simp only [y]; ring
    have e2 : y ⬝ᵥ y - 2 * t * ∑ i, ν i * y i ^ 2 = X := by
      rw [dotProduct, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by have := (p i).ne'; simp only [y]; field_simp
    have cs : X ^ 2 / N ≤ y ⬝ᵥ y := by
      have := sum_mul_sq_le_sq_mul_sq univ a y
      simp only [pow_two (a _), pow_two (y _)] at this
      rw [div_le_iff₀' N0, ← e1, ← d4]; exact this
    have e3 := mul_le_mul_of_nonneg_left (hq' y) (show 0 ≤ 2 * t by positivity)
    rw [e1] at e3
    have e4 : X ^ 2 / N ≤ X := by nlinarith [mul_le_mul_of_nonneg_right (hb.trans hb1.le) (sub_nonneg.2 cs)]
    rw [div_le_iff₀ N0] at e4
    by_contra hc
    nlinarith [not_le.1 hc]
  have hm : Measurable fun z : ι → ℝ => ENNReal.ofReal (Real.exp (t * qf M z + α * (g ⬝ᵥ z))) := by
    unfold qf dotProduct mulVec dotProduct
    fun_prop
  rw [← (Wick.gauss_rot_inv U hU).lintegral_comp hm]
  have e : ∀ y, Real.exp (t * qf M (U *ᵥ y) + α * (g ⬝ᵥ U *ᵥ y)) = ∏ i, Real.exp (t * ν i * y i ^ 2 + α * a i * y i) := fun y => by
    rw [d3, d2, ← Real.exp_sum, dotProduct, mul_sum, mul_sum, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by ring)
  have lt : ∀ i, 2 * (t * ν i) < 1 := fun i => (hν i).trans_lt hb1
  simp only [e]
  rw [γ, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod
      (f := fun i z => Real.exp (t * ν i * z ^ 2 + α * a i * z)) fun i => (gauss_lin (lt i) _).1)
      (ae_of_all _ fun g => prod_nonneg fun _ _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal (((integral_fintype_prod_eq_prod (fun i z => Real.exp (t * ν i * z ^ 2 + α * a i * z))).trans
    (prod_congr rfl fun i _ => (gauss_lin (lt i) _).2)).le.trans ?_)
  rw [← Real.exp_sum, Real.exp_le_exp, sum_add_distrib]
  have tr := tr_pow hU' hJ
  have hc : 0 ≤ c4 b n := by
    have : 0 < 1 - b := by linarith
    unfold c4; positivity
  refine add_le_add ((sum_le_sum fun i _ => log_le' (hν i) b0 hb1 n).trans ?_) ?_
  · have e : ∑ i, (2 * (t * ν i) / 2 + (2 * (t * ν i)) ^ 2 / 4 + (2 * (t * ν i)) ^ 3 / 6 + c4 b n * (2 * (t * ν i)) ^ 4) =
        t * ∑ i, ν i ^ 1 + t ^ 2 * ∑ i, ν i ^ 2 + (2 * t) ^ 3 / 6 * ∑ i, ν i ^ 3 + c4 b n * (2 * t) ^ 4 * ∑ i, ν i ^ 4 := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e, ← tr 1, ← tr 2, ← tr 3, ← tr 4, pow_one]
    have := mul_le_mul_of_nonneg_left h1 ht
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (2 * t) ^ 3 / 6 by positivity)
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ c4 b n * (2 * t) ^ 4 by positivity)
    linarith
  · have e : ∑ i, (α * a i) ^ 2 / (1 - 2 * (t * ν i)) / 2 = (∑ i, a i ^ 2 / (1 - 2 * (t * ν i))) * (α ^ 2 / 2) := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    rw [e]
    exact (mul_le_mul_of_nonneg_right hX (by positivity)).trans_eq (by ring)

end MoulinTracked.Proof.Lines35.Lay
