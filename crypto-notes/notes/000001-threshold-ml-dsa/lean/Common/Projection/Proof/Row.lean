import Common.Projection.Proof.Poisson

/-! # The mean of Theta over one ternary row. A ternary entry has E exp(i t e) = (2 + 2 cos t)/4 = cos^2(t/2). -/

open scoped BigOperators Real

namespace Common.Projection

lemma sum_tdec (t : ℝ) : ∑ e : Fin 4, Complex.exp (((t * (tdec e : ℝ) : ℝ) : ℂ) * Complex.I) =
    ((4 * Real.cos (t / 2) ^ 2 : ℝ) : ℂ) := by
  have hc : 4 * Real.cos (t / 2) ^ 2 = 2 + 2 * Real.cos t := by
    rw [Real.cos_sq (t / 2)]; ring_nf
  rw [hc, Fin.sum_univ_four]
  have h0 : tdec 0 = 0 := rfl
  have h1 : tdec 1 = 0 := rfl
  have h2 : tdec 2 = 1 := rfl
  have h3 : tdec 3 = -1 := rfl
  rw [h0, h1, h2, h3]
  push_cast
  rw [Complex.cos]
  simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, mul_neg, neg_mul]
  ring

/-- The mean of cos(phi (<r, v> + y)) over ternary rows: cos(phi y) prod_i cos^2(phi v_i / 2). -/
lemma row_cos (m : ℕ) (v : Fin m → ℤ) (y : ℤ) (φ : ℝ) :
    ∑ r : Fin m → Fin 4, Real.cos (φ * ((∑ i, tdec (r i) * v i + y : ℤ) : ℝ)) =
      4 ^ m * Real.cos (φ * y) * ∏ i, Real.cos (φ * v i / 2) ^ 2 := by
  have hre : ∀ r : Fin m → Fin 4, Real.cos (φ * ((∑ i, tdec (r i) * v i + y : ℤ) : ℝ)) =
      (Complex.exp (((φ * y : ℝ) : ℂ) * Complex.I) *
        ∏ i, Complex.exp ((((φ * v i) * (tdec (r i) : ℝ) : ℝ) : ℂ) * Complex.I)).re := by
    intro r
    rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [Finset.sum_congr rfl (fun r _ => hre r), ← Complex.re_sum, ← Finset.mul_sum]
  have hsw : ∑ r : Fin m → Fin 4, ∏ i, Complex.exp ((((φ * v i) * (tdec (r i) : ℝ) : ℝ) : ℂ) * Complex.I) =
      ∏ i, ∑ e : Fin 4, Complex.exp ((((φ * v i) * (tdec e : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [hsw]
  simp_rw [sum_tdec]
  rw [← Complex.ofReal_prod, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [mul_div_assoc]
  ring

/-- Hop 2. -/
theorem rowMean_holds : RowMean := by
  intro m a Q ha hQ v y
  have hP := poisson_holds a Q ha hQ
  have hth : ∀ r : Fin m → Fin 4, theta a Q ((∑ i, tdec (r i) * v i + y : ℤ) : ℝ) =
      ∑' n : ℤ, cf a Q n * Real.cos (2 * π * n * ((∑ i, tdec (r i) * v i + y : ℤ) : ℝ) / Q) :=
    fun r => (hP _).tsum_eq.symm
  simp_rw [hth]
  rw [← Summable.tsum_finsetSum (fun r _ => (hP _).summable), ← tsum_div_const]
  congr 1; funext n
  rw [← Finset.mul_sum]
  have := row_cos m v y (2 * π * n / Q)
  have e1 : ∀ r : Fin m → Fin 4, Real.cos (2 * π * n * ((∑ i, tdec (r i) * v i + y : ℤ) : ℝ) / Q) =
      Real.cos (2 * π * n / Q * ((∑ i, tdec (r i) * v i + y : ℤ) : ℝ)) := fun r => by ring_nf
  simp_rw [e1, this]
  have e2 : ∀ i, 2 * π * n / Q * (v i : ℝ) / 2 = π * n * v i / Q := fun i => by ring
  simp_rw [e2]
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

end Common.Projection
