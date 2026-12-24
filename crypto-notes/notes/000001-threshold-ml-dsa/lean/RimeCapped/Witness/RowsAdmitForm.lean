import RimeCapped.Witness.QuadraticPlan
/-! # A bound on the Gaussian mean for a form Cᵀ D C - τ, from the rows of C Cᵀ -/
noncomputable section
namespace RimeCapped.Wit
open Finset MeasureTheory ProbabilityTheory Real Matrix
variable {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) (J : Finset (Fin N))

/-- The places of J in C x are short if the rows of C Cᵀ on J have small sums. -/
theorem gersh {R : ℝ} (h0 : 0 ≤ R) (h : ∀ p ∈ J, ∑ p' ∈ J, |(C * Cᵀ) p p'| ≤ R) (x : Fin N → ℝ) : ∑ p ∈ J, (C *ᵥ x) p ^ 2 ≤ R * (x ⬝ᵥ x) := by
  set y := C *ᵥ x
  set S := ∑ p ∈ J, y p ^ 2 with hS
  let v : Fin N → ℝ := fun e => ∑ p ∈ J, y p * C p e
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have e1 : S = ∑ e, v e * x e := by
    simp only [v, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => by simp only [mul_assoc, ← mul_sum, sq]; rfl
  have e2 : ∑ e, v e ^ 2 = ∑ p ∈ J, ∑ p' ∈ J, y p * y p' * (C * Cᵀ) p p' := by
    simp only [v, sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p' _ => ?_
    rw [mul_apply, mul_sum]
    exact sum_congr rfl fun e _ => by rw [transpose_apply]; ring
  have sym (p p') : (C * Cᵀ) p p' = (C * Cᵀ) p' p := by simp only [mul_apply, transpose_apply, mul_comm]
  have e3 : ∑ e, v e ^ 2 ≤ R * S := by
    rw [e2]
    calc _ ≤ ∑ p ∈ J, ∑ p' ∈ J, (y p ^ 2 * |(C * Cᵀ) p p'| / 2 + y p' ^ 2 * |(C * Cᵀ) p' p| / 2) := sum_le_sum fun p _ => sum_le_sum fun p' _ => by
          rw [sym p' p]
          have := abs_nonneg ((C * Cᵀ) p p')
          have a : |y p * y p'| ≤ (y p ^ 2 + y p' ^ 2) / 2 := abs_le.2 ⟨by nlinarith [sq_nonneg (y p + y p')], by nlinarith [sq_nonneg (y p - y p')]⟩
          calc _ ≤ |y p * y p'| * |(C * Cᵀ) p p'| := (le_abs_self _).trans_eq (abs_mul _ _)
            _ ≤ _ := by nlinarith
      _ = ∑ p ∈ J, y p ^ 2 * ∑ p' ∈ J, |(C * Cᵀ) p p'| := by
          simp only [sum_add_distrib]
          rw [sum_comm (f := fun p p' => y p' ^ 2 * |(C * Cᵀ) p' p| / 2), ← sum_add_distrib]
          exact sum_congr rfl fun p _ => by rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ R * S := by rw [hS, mul_sum]; exact sum_le_sum fun p hp => by rw [mul_comm R]; gcongr; exact h p hp
  have cs := sum_mul_sq_le_sq_mul_sq univ v x
  have X : ∑ e, x e ^ 2 = x ⬝ᵥ x := by simp only [sq, dotProduct]
  have X0 : 0 ≤ x ⬝ᵥ x := X ▸ sum_nonneg fun _ _ => sq_nonneg _
  rw [← e1, X] at cs
  rcases S0.eq_or_lt with z | z
  · rw [← z]; positivity
  · exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right e3 X0]) z

/-- The exponent of the bound, for n places of which i lie in J. -/
def expo (k δ τ w s1 s2 q1 q2 n i : ℝ) : ℝ := w * (k * n + δ * i) - τ * n +
  (k ^ 2 * n * s2 + 2 * k * δ * i * s2 + δ ^ 2 * i * q2 - 2 * τ * w * (k * n + δ * i) + τ ^ 2 * n) / (1 - 2 * (k * s1 + δ * q1 - τ))
theorem part (h : Quadratic) {k δ τ w s1 s2 q1 q2 : ℝ} (hk : 0 ≤ k) (hδ : 0 ≤ δ) (hs : 0 ≤ s1) (hq : 0 ≤ q1) (diag : ∀ p, (C * Cᵀ) p p = w)
    (r1 : ∀ p, ∑ p', |(C * Cᵀ) p p'| ≤ s1) (r2 : ∀ p, ∑ p', (C * Cᵀ) p p' ^ 2 ≤ s2) (j1 : ∀ p ∈ J, ∑ p' ∈ J, |(C * Cᵀ) p p'| ≤ q1)
    (j2 : ∀ p ∈ J, ∑ p' ∈ J, (C * Cᵀ) p p' ^ 2 ≤ q2) (L0 : 0 ≤ k * s1 + δ * q1 - τ) (L1 : 2 * (k * s1 + δ * q1 - τ) < 1) :
    ∫⁻ x, .ofReal (exp (∑ p, (k + if p ∈ J then δ else 0) * (C *ᵥ x) p ^ 2 - τ * (x ⬝ᵥ x))) ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤
      .ofReal (exp (expo k δ τ w s1 s2 q1 q2 N #J)) := by
  set G := C * Cᵀ with hG
  let d : Fin N → ℝ := fun p => k + if p ∈ J then δ else 0
  let W := Cᵀ * diagonal d * C
  have sym (p p') : G p' p = G p p' := by simp only [hG, mul_apply, transpose_apply, mul_comm]
  have form (x) : x ⬝ᵥ (W - τ • 1) *ᵥ x = ∑ p, d p * (C *ᵥ x) p ^ 2 - τ * (x ⬝ᵥ x) := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]
    simp only [dotProduct, mulVec_diagonal, sq]
    congr 1; exact sum_congr rfl fun _ _ => by ring
  have split (f : Fin N → ℝ) : ∑ p, d p * f p = k * ∑ p, f p + δ * ∑ p ∈ J, f p := by
    simp only [d, add_mul, sum_add_distrib, ite_mul, zero_mul, mul_sum, sum_ite_mem, univ_inter]
  have t1 : W.trace = w * (k * N + δ * #J) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← hG, trace]
    simp only [diag_apply, mul_diagonal, diag, mul_comm w, split, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have t2 : (W * W).trace ≤ k ^ 2 * N * s2 + 2 * k * δ * #J * s2 + δ ^ 2 * #J * q2 := by
    have : (W * W).trace = ∑ p, d p * ∑ p', d p' * G p p' ^ 2 := by
      rw [show W * W = Cᵀ * (diagonal d * G * diagonal d * C) by simp only [W, hG, Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc, ← hG, trace]
      refine sum_congr rfl fun p _ => ?_
      simp only [diag_apply, mul_apply (M := diagonal d * G * diagonal d), mul_diagonal, diagonal_mul, mul_sum, sym p]
      exact sum_congr rfl fun _ _ => by ring
    have a : ∑ p, ∑ p', G p p' ^ 2 ≤ N * s2 := (sum_le_sum fun p _ => r2 p).trans_eq (by simp)
    have b : ∑ p ∈ J, ∑ p', G p p' ^ 2 ≤ #J * s2 := (sum_le_sum fun p _ => r2 p).trans_eq (by simp)
    have b' : ∑ p, ∑ p' ∈ J, G p p' ^ 2 ≤ #J * s2 := by rw [sum_comm]; simpa only [sym] using b
    have c : ∑ p ∈ J, ∑ p' ∈ J, G p p' ^ 2 ≤ #J * q2 := (sum_le_sum j2).trans_eq (by simp)
    simp only [this, split, sum_add_distrib, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left a (mul_nonneg hk hk), mul_le_mul_of_nonneg_left b (mul_nonneg hk hδ),
      mul_le_mul_of_nonneg_left b' (mul_nonneg hk hδ), mul_le_mul_of_nonneg_left c (mul_nonneg hδ hδ)]
  have := h N (W - τ • 1) _ (by simp [W, transpose_mul, Matrix.mul_assoc]) (fun x => ?_) L0 L1
  · simp only [form] at this
    refine this.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
    simp only [expo, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, trace_sub, trace_smul, trace_one,
      Fintype.card_fin, smul_eq_mul, t1]
    gcongr
    linarith
  · rw [form, split]
    nlinarith [mul_le_mul_of_nonneg_left (gersh C univ hs (fun p _ => r1 p) x) hk, mul_le_mul_of_nonneg_left (gersh C J hq j1 x) hδ]
end RimeCapped.Wit
