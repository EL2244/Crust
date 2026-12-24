import LowerBounds.Reject.AnyLaw.Covariance.Proof.Defs
import LowerBounds.Reject.Gauss.Proof.Inverse
/-! # The quadratic form of the shift

The matrix `gram C c` is `c r` times `Cᵀ C` on polynomial `r`. Its form is bounded by the stretch of `C`, and its Laplace
transform by a product over the polynomials. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Matrix Finset
open LowerBounds.Reject.Gauss (Vec seen form seen_nonneg laplace_form)
open scoped ENNReal NNReal

variable {R n : ℕ}

/-- A matrix and its transpose stretch alike. -/
theorem seen_transpose_le {C : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ} (h : ∀ v, seen C v ≤ τ ^ 2 * ∑ a, v a ^ 2)
    (v : Fin n → ℝ) : seen Cᵀ v ≤ τ ^ 2 * ∑ a, v a ^ 2 := by
  set w : Fin n → ℝ := fun b => ∑ a, C b a * v a with hw
  have e0 : seen Cᵀ v = ∑ b, w b ^ 2 := by simp only [seen, transpose_apply, hw]
  have e1 : ∑ b, w b ^ 2 = ∑ a, v a * ∑ b, C b a * w b := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sq]
    nth_rewrite 1 [hw]
    rw [sum_mul]
    exact sum_congr rfl fun a _ => by ring
  have cs := sum_mul_sq_le_sq_mul_sq univ v fun a => ∑ b, C b a * w b
  have h2 : ∑ a, (∑ b, C b a * w b) ^ 2 ≤ τ ^ 2 * ∑ b, w b ^ 2 := h w
  have hv : 0 ≤ ∑ a, v a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0 ≤ ∑ b, w b ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← e1] at cs
  rw [e0]
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : (∑ b, w b ^ 2) * (∑ b, w b ^ 2) ≤ (τ ^ 2 * ∑ a, v a ^ 2) * ∑ b, w b ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 hv
      nlinarith
    exact le_of_mul_le_mul_right this h0

/-- The matrix with the block `c r · Cᵀ C` on polynomial `r`. -/
def gram (C : Matrix (Fin n) (Fin n) ℝ) (c : Fin R → ℝ) : Matrix (Fin R × Fin n) (Fin R × Fin n) ℝ :=
  fun p q => if p.1 = q.1 then c p.1 * ∑ a, C a p.2 * C a q.2 else 0

theorem gram_mulVec (C : Matrix (Fin n) (Fin n) ℝ) (c : Fin R → ℝ) (g : Vec R n) (p : Fin R × Fin n) :
    (gram C c *ᵥ g) p = c p.1 * ∑ a, C a p.2 * ∑ k, C a k * g (p.1, k) := by
  simp only [mulVec, dotProduct, gram, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [sum_eq_single p.1 (fun r _ hr => by simp [hr.symm]) (by simp)]
  simp only [if_true, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun k _ => by ring

theorem gram_form (C : Matrix (Fin n) (Fin n) ℝ) (c : Fin R → ℝ) (g : Vec R n) :
    g ⬝ᵥ gram C c *ᵥ g = form Cᵀ c g := by
  simp only [dotProduct, gram_mulVec, Fintype.sum_prod_type, form, seen, transpose_apply]
  refine sum_congr rfl fun r _ => ?_
  set w : Fin n → ℝ := fun a => ∑ k, C a k * g (r, k) with hw
  calc ∑ b, g (r, b) * (c r * ∑ a, C a b * w a) = ∑ b, ∑ a, c r * (C a b * g (r, b) * w a) :=
        sum_congr rfl fun b _ => by
          rw [mul_sum, mul_sum]; exact sum_congr rfl fun a _ => by ring
    _ = c r * ∑ a, w a ^ 2 := by
        rw [sum_comm, mul_sum]
        exact sum_congr rfl fun a _ => by rw [← mul_sum, ← sum_mul, sq]

theorem gram_posSemidef (C : Matrix (Fin n) (Fin n) ℝ) {c : Fin R → ℝ} (hc : ∀ r, 0 ≤ c r) :
    (gram C c).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun g => ?_
  · ext p q
    simp only [conjTranspose_apply, gram, star_trivial]
    by_cases h : p.1 = q.1
    · rw [if_pos h, if_pos h.symm, h]
      exact congrArg _ (sum_congr rfl fun a _ => mul_comm _ _)
    · rw [if_neg h, if_neg (Ne.symm h)]
  · rw [star_trivial, gram_form]
    exact Gauss.form_nonneg _ hc g

theorem gram_le {C : Matrix (Fin n) (Fin n) ℝ} {c : Fin R → ℝ} {τ h : ℝ} (hC : ChallengeOk τ C) (hc : ∀ r, 0 ≤ c r)
    (hh : ∀ r, c r * τ ^ 2 ≤ h) (g : Vec R n) : g ⬝ᵥ gram C c *ᵥ g ≤ h * (g ⬝ᵥ g) := by
  rw [gram_form, form, dotProduct, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun r _ => ?_
  have h1 := seen_transpose_le hC.2 fun a => g (r, a)
  have h2 : 0 ≤ ∑ a, g (r, a) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc c r * seen Cᵀ (fun a => g (r, a)) ≤ c r * (τ ^ 2 * ∑ a, g (r, a) ^ 2) := mul_le_mul_of_nonneg_left h1 (hc r)
    _ = c r * τ ^ 2 * ∑ a, g (r, a) ^ 2 := by ring
    _ ≤ h * ∑ a, g (r, a) ^ 2 := mul_le_mul_of_nonneg_right (hh r) h2
    _ = _ := by simp only [sq]

theorem gram_laplace {C : Matrix (Fin n) (Fin n) ℝ} {c : Fin R → ℝ} {τ t : ℝ} (hτ : 0 < τ) (hC : ChallengeOk τ C)
    (hc : ∀ r, 0 ≤ c r) (ht : 0 ≤ t) :
    ∫ g, exp (-(t * (g ⬝ᵥ gram C c *ᵥ g))) ∂normal (Fin R × Fin n) ≤
      ∏ r, (1 + 2 * t * (c r * τ ^ 2)) ^ (-(n / (2 * τ)) : ℝ) := by
  have h1 : n * τ ≤ ∑ a, ∑ b, Cᵀ a b ^ 2 := by
    rw [sum_comm]; exact hC.1.ge
  have := laplace_form (R := R) Cᵀ (fun _ => 1) hc hτ ht h1 (seen_transpose_le hC.2)
  simp only [gram_form, mul_comm t, normal]
  refine this.trans (le_of_eq (prod_congr rfl fun r _ => ?_))
  congr 1
  push_cast; ring

/-- Bernoulli's inequality bounds the product by the sum of the `Ω r` and their bound `h` alone. -/
theorem prod_le_rpow {Ω : Fin R → ℝ} {m τ h ν : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hh : 0 < h) (hν : 0 ≤ ν)
    (h0 : ∀ r, 0 ≤ Ω r) (h1 : ∀ r, τ * Ω r / m ≤ h) :
    ∏ r, (1 + 2 * (ν / h) * τ * Ω r / m) ^ (-(m / (2 * τ))) ≤ (1 + 2 * ν) ^ (-((∑ r, Ω r) / (2 * h))) := by
  have hp : 0 < 1 + 2 * ν := by positivity
  rw [sum_div, ← sum_neg_distrib, rpow_sum_of_pos hp]
  refine prod_le_prod₀ (fun r _ => rpow_nonneg (by have := h0 r; positivity) _) fun r _ => ?_
  have hΩ := h0 r
  set s := τ * Ω r / m / h with hs
  have s0 : 0 ≤ s := by positivity
  have s1 : s ≤ 1 := (div_le_one hh).2 (h1 r)
  have b := rpow_one_add_le_one_add_mul_self (s := 2 * ν) (by linarith) s0 s1
  have e1 : 1 + 2 * (ν / h) * τ * Ω r / m = 1 + s * (2 * ν) := by rw [hs]; field_simp
  have e2 : -(Ω r / (2 * h)) = s * -(m / (2 * τ)) := by rw [hs]; field_simp
  rw [e1, e2, rpow_mul hp.le]
  exact rpow_le_rpow_of_nonpos (rpow_pos_of_pos hp _) b (neg_nonpos.2 (by positivity))

end LowerBounds.Reject.AnyLaw.Covariance
