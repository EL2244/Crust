import Rime.Mldsa87.Proof.MarkPolySpec
noncomputable section
namespace Rime.Lemmas.OneRound.Mark.Node
open Classical Finset Polynomial
variable {E : Type} [Fintype E] (v : (E → Bool) → ℝ)

theorem eval_poly (z : ℂ) : (poly v).eval z = ∑ b, (v b : ℂ) * ∏ x, if b x then z else 1 - z := by
  simp only [poly, eval_finsetSum, eval_mul, eval_C, eval_prod]
  refine sum_congr rfl fun b _ => congrArg _ (prod_congr rfl fun x _ => ?_)
  split <;> simp
theorem eval_real (z : ℝ) : (poly v).eval (z : ℂ) = rate v z := by
  rw [eval_poly, rate]
  push_cast
  refine sum_congr rfl fun b _ => congrArg _ (prod_congr rfl fun x _ => ?_)
  split <;> simp
theorem prod_zero (T : Finset E) (b : E → Bool) :
    ∏ x ∈ T, (if b x then (0 : ℂ) else 1) = if ∀ x ∈ T, b x = false then 1 else 0 := by
  split
  · next h => exact prod_eq_one fun x hx => by simp [h x hx]
  · next h =>
    push Not at h
    obtain ⟨x, hx, e⟩ := h
    exact prod_eq_zero hx (by simpa using e)
theorem coeff_zero : (poly v).coeff 0 = v (fun _ => false) := by
  rw [coeff_zero_eq_eval_zero, eval_poly, sum_eq_single fun _ => false]
  · simp
  · intro b _ hb
    rw [sub_zero, prod_zero, if_neg, mul_zero]
    exact fun h => hb (funext fun x => h x (mem_univ x))
  · simp
theorem coeff_one : (poly v).coeff 1 = slope v := by
  have e : (poly v).coeff 1 = (derivative (poly v)).eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
  have one (b : E → Bool) (x : E) : ((∏ y ∈ univ.erase x, if b y then X else 1 - X : ℂ[X]) *
      derivative (if b x then X else 1 - X : ℂ[X])).eval 0 =
      (if b = fun y => decide (y = x) then 1 else 0) - if b = fun _ => false then 1 else 0 := by
    have p : (∏ y ∈ univ.erase x, if b y then X else 1 - X : ℂ[X]).eval 0 =
        if ∀ y ∈ univ.erase x, b y = false then 1 else 0 := by
      rw [eval_prod, ← prod_zero]
      refine prod_congr rfl fun y _ => ?_
      split <;> simp
    rw [eval_mul, p]
    by_cases h : ∀ y ∈ univ.erase x, b y = false
    · rw [if_pos h]
      cases hx : b x
      · have e0 : b = fun _ => false := funext fun y => by
          by_cases e : y = x
          · rw [e, hx]
          · exact h y (mem_erase.2 ⟨e, mem_univ y⟩)
        have e1 : b ≠ fun y => decide (y = x) := fun e => by simpa [hx] using congrFun e x
        rw [if_neg e1, if_pos e0]; simp
      · have e1 : b = fun y => decide (y = x) := funext fun y => by
          by_cases e : y = x
          · rw [e, hx]; simp
          · rw [h y (mem_erase.2 ⟨e, mem_univ y⟩)]; simp [e]
        have e0 : b ≠ fun _ => false := fun e => by simpa [hx] using congrFun e x
        rw [if_pos e1, if_neg e0]; simp
    · have e0 : b ≠ fun _ => false := fun e => h fun y _ => congrFun e y
      have e1 : b ≠ fun y => decide (y = x) := fun e => h fun y hy => by
        rw [e]; simpa using (mem_erase.1 hy).1
      rw [if_neg h, if_neg e0, if_neg e1]; simp
  rw [e, poly, derivative_sum, eval_finsetSum]
  simp only [derivative_C_mul, derivative_prod_finset, eval_mul, eval_C, eval_finsetSum]
  simp only [← eval_mul, one, mul_sum, mul_sub, mul_ite, mul_one, mul_zero]
  rw [sum_comm, slope]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [sum_sub_distrib]
  simp
theorem grows_mono {c c' : ℝ} (h : c ≤ c') (g : Grows v c) : Grows v c' := fun z =>
  (g z).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (norm_nonneg z)))
theorem ties : Ties := fun _ _ v => ⟨eval_real v, coeff_zero v, coeff_one v, fun _ _ => grows_mono v⟩
end Rime.Lemmas.OneRound.Mark.Node
