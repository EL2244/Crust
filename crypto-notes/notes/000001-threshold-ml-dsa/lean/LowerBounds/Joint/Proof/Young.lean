import Mathlib

/-! # A Young inequality on a finite abelian group

For sub-probabilities `u`, `v` and a set `J`, the sum of `u(x)^θ v(y)^θ` over `x + y ∈ J` is bounded by a norm of the Fourier
transform of `J`. The proof is one use of Hadamard's three-lines theorem. -/

open Finset Complex

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `t ^ s` for `t > 0`, and `0` at `t = 0`. -/
noncomputable def pw0 (t : ℝ) (s : ℂ) : ℂ := if t = 0 then 0 else (t : ℂ) ^ s

theorem norm_pw0 {t : ℝ} (h : 0 ≤ t) (s : ℂ) : ‖pw0 t s‖ = if t = 0 then 0 else t ^ s.re := by
  unfold pw0
  split_ifs with c
  · simp
  · exact norm_cpow_eq_rpow_re_of_pos (lt_of_le_of_ne h (Ne.symm c)) s

theorem pw0_real {t s : ℝ} (h : 0 ≤ t) (hs : s ≠ 0) : pw0 t s = (t ^ s : ℝ) := by
  unfold pw0
  split_ifs with c
  · simp [c, hs]
  · rw [ofReal_cpow h]

theorem diff_pw0 (t : ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ fun z => pw0 t (f z) := by
  unfold pw0
  split_ifs with c
  · exact differentiable_const _
  · exact hf.const_cpow (.inl (by exact_mod_cast c))

theorem parseval (c : G → ℂ) : ∑ χ : AddChar G ℂ, ‖∑ x, c x * χ (-x)‖ ^ 2 = Fintype.card G * ∑ x, ‖c x‖ ^ 2 := by
  have sq' : ∀ x : ℂ, ((‖x‖ ^ 2 : ℝ) : ℂ) = x * conj x := fun x => by rw [mul_conj']; push_cast; rfl
  apply ofReal_injective
  simp only [ofReal_sum, ofReal_mul, ofReal_natCast, sq', map_sum, map_mul, sum_mul_sum, ← AddChar.map_neg_eq_conj, neg_neg]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, sum_congr rfl fun y _ => show ∑ χ : AddChar G ℂ, c x * χ (-x) * (conj (c y) * χ y) =
    c x * conj (c y) * if y = x then (Fintype.card G : ℂ) else 0 from by
      rw [← show (if -x + y = 0 then (Fintype.card G : ℂ) else 0) = _ from if_congr (neg_add_eq_zero.trans eq_comm) rfl rfl,
        ← AddChar.sum_apply_eq_ite, mul_sum]
      exact sum_congr rfl fun χ _ => by rw [AddChar.map_add_eq_mul]; ring]
  simp [mul_comm]

theorem young (J : Finset G) {u v : G → ℝ} (u0 : ∀ x, 0 ≤ u x) (v0 : ∀ x, 0 ≤ v x) (u1 : ∑ x, u x ≤ 1) (v1 : ∑ x, v x ≤ 1)
    {a : ℝ} (ha : 1 ≤ a) : ∑ x, ∑ y, (if x + y ∈ J then u x ^ ((1 + 1 / a) / 2) * v y ^ ((1 + 1 / a) / 2) else 0) ≤
      ((∑ χ : AddChar G ℂ, ‖∑ j ∈ J, χ j‖ ^ a) / Fintype.card G) ^ (1 / a) := by
  have a0 : 0 < a := by linarith
  have c0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set k : AddChar G ℂ → ℂ := fun χ => ∑ j ∈ J, χ j with hk
  let U : (G → ℝ) → ℂ → AddChar G ℂ → ℂ := fun u z χ => ∑ x, pw0 (u x) ((1 + z) / 2) * χ (-x)
  let F : ℂ → ℂ := fun z => ∑ χ, k χ / ‖k χ‖ * pw0 ‖k χ‖ (a * z) * (U u z χ * U v z χ)
  have re2 : ∀ z : ℂ, ((1 + z) / 2).re = (1 + z.re) / 2 := fun z => by simp
  have ph : ∀ χ, ‖k χ / ‖k χ‖‖ ≤ 1 := fun χ => by rw [norm_div, norm_real, norm_norm]; exact div_self_le_one _
  have nF : ∀ z, ‖F z‖ ≤ ∑ χ, ‖pw0 ‖k χ‖ (a * z)‖ * (‖U u z χ‖ * ‖U v z χ‖) := fun z =>
    (norm_sum_le _ _).trans (sum_le_sum fun χ _ => by
      rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (ph χ)) (by positivity))
  have nU : ∀ (u : G → ℝ) z χ, ‖U u z χ‖ ≤ ∑ x, ‖pw0 (u x) ((1 + z) / 2)‖ := fun u z χ =>
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => by rw [norm_mul, AddChar.norm_apply, mul_one]))
  have le1 : ∀ {u : G → ℝ}, (∀ x, 0 ≤ u x) → ∑ x, u x ≤ 1 → ∀ x, u x ≤ 1 := fun h0 h1 x =>
    (single_le_sum (fun x _ => h0 x) (mem_univ x)).trans h1
  have main := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F (z := (1 / a : ℝ))
    (a := Fintype.card G) (b := ∑ χ, ‖k χ‖ ^ a)
    ⟨by simp; positivity, by simpa using inv_le_one_of_one_le₀ ha⟩
    (Differentiable.diffContOnCl (Differentiable.fun_sum fun χ _ =>
      ((differentiable_const _).mul (diff_pw0 _ (by fun_prop))).mul
        ((Differentiable.fun_sum fun x _ => (diff_pw0 _ (by fun_prop)).mul (differentiable_const _)).mul
          (Differentiable.fun_sum fun x _ => (diff_pw0 _ (by fun_prop)).mul (differentiable_const _)))))
    ⟨∑ χ, (1 + ‖k χ‖) ^ a * (Fintype.card G * Fintype.card G), by
      rintro _ ⟨z, ⟨z0, z1⟩, rfl⟩
      have b : ∀ {u : G → ℝ}, (∀ x, 0 ≤ u x) → ∑ x, u x ≤ 1 → ∀ χ, ‖U u z χ‖ ≤ Fintype.card G := fun h0 h1 χ =>
        (nU _ z χ).trans ((sum_le_card_nsmul _ _ 1 fun x _ => by
          rw [norm_pw0 (h0 x), re2]
          split_ifs; exacts [zero_le_one, Real.rpow_le_one (h0 x) (le1 h0 h1 x) (by linarith)]).trans (by simp))
      refine (nF z).trans (sum_le_sum fun χ _ => mul_le_mul ?_ (mul_le_mul (b u0 u1 χ) (b v0 v1 χ) (norm_nonneg _) c0.le)
        (by positivity) (by positivity))
      rw [norm_pw0 (norm_nonneg _), re_ofReal_mul]
      split_ifs
      · positivity
      · exact (Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _)) (by nlinarith))⟩
    (fun z hz => by
      have hz : z.re = 0 := hz
      have p : ∀ {u : G → ℝ}, (∀ x, 0 ≤ u x) → ∑ x, u x ≤ 1 → ∑ χ, ‖U u z χ‖ ^ 2 ≤ Fintype.card G := fun h0 h1 => by
        rw [parseval]
        refine mul_le_of_le_one_right c0.le (le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) h1)
        rw [norm_pw0 (h0 x), re2, hz]
        split_ifs with c
        · simp [c]
        · rw [← Real.rpow_natCast, ← Real.rpow_mul (h0 x)]; norm_num
      refine (nF z).trans ((sum_le_sum (g := fun χ => (‖U u z χ‖ ^ 2 + ‖U v z χ‖ ^ 2) / 2) fun χ _ => ?_).trans ?_)
      · have : ‖pw0 ‖k χ‖ (a * z)‖ ≤ 1 := by
          rw [norm_pw0 (norm_nonneg _), re_ofReal_mul, hz]; split_ifs <;> simp
        nlinarith [sq_nonneg (‖U u z χ‖ - ‖U v z χ‖), mul_nonneg (norm_nonneg (U u z χ)) (norm_nonneg (U v z χ))]
      · rw [← sum_div, sum_add_distrib]; linarith [p u0 u1, p v0 v1])
    fun z hz => by
      have hz : z.re = 1 := hz
      have p : ∀ {u : G → ℝ}, (∀ x, 0 ≤ u x) → ∑ x, u x ≤ 1 → ∀ χ, ‖U u z χ‖ ≤ 1 := fun h0 h1 χ =>
        (nU _ z χ).trans (le_trans (le_of_eq (sum_congr rfl fun x _ => by
          rw [norm_pw0 (h0 x), re2, hz]; split_ifs with c <;> simp [*])) h1)
      refine (nF z).trans (sum_le_sum fun χ _ => (mul_le_of_le_one_right (norm_nonneg _)
        (mul_le_one₀ (p u0 u1 χ) (norm_nonneg _) (p v0 v1 χ))).trans ?_)
      rw [norm_pw0 (norm_nonneg _), re_ofReal_mul, hz, mul_one]
      split_ifs; exacts [by positivity, le_rfl]
  set B := ∑ x, ∑ y, (if x + y ∈ J then u x ^ ((1 + 1 / a) / 2) * v y ^ ((1 + 1 / a) / 2) else 0) with hB
  have val : F (1 / a : ℝ) = (Fintype.card G * B : ℝ) := by
    have θ0 : (1 + 1 / a) / 2 ≠ 0 := by positivity
    have e1 : ∀ χ, k χ / ‖k χ‖ * pw0 ‖k χ‖ (a * (1 / a : ℝ)) = k χ := fun χ => by
      rw [← ofReal_mul, mul_one_div_cancel a0.ne', pw0_real (norm_nonneg _) one_ne_zero, Real.rpow_one]
      by_cases c : k χ = 0
      · simp [c]
      · rw [div_mul_cancel₀ _ (by simpa using c)]
    have e2 : ((1 + (1 / a : ℝ)) / 2 : ℂ) = ((1 + 1 / a) / 2 : ℝ) := by push_cast; rfl
    simp only [F, U, e1, e2, pw0_real (u0 _) θ0, pw0_real (v0 _) θ0, sum_mul_sum]
    simp only [hB, mul_sum, ofReal_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun χ _ => show k χ * (((u x ^ ((1 + 1 / a) / 2) : ℝ) : ℂ) * χ (-x) * ((v y ^ ((1 + 1 / a) / 2) : ℝ) * χ (-y))) =
      (u x ^ ((1 + 1 / a) / 2) * v y ^ ((1 + 1 / a) / 2) : ℝ) * ∑ j ∈ J, χ (j - (x + y)) from by
        simp only [hk, sum_mul, mul_sum, sub_eq_add_neg, neg_add, AddChar.map_add_eq_mul]
        exact sum_congr rfl fun j _ => by push_cast; ring, ← mul_sum, sum_comm]
    simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, sum_ite_eq']
    split_ifs <;> push_cast <;> ring
  have B0 : 0 ≤ B := sum_nonneg fun x _ => sum_nonneg fun y _ => by
    split_ifs; exacts [mul_nonneg (Real.rpow_nonneg (u0 x) _) (Real.rpow_nonneg (v0 y) _), le_rfl]
  rw [val, norm_real, Real.norm_of_nonneg (mul_nonneg c0.le B0), ofReal_re, Real.rpow_sub c0, Real.rpow_one] at main
  rw [Real.div_rpow (sum_nonneg fun _ _ => by positivity) c0.le]
  refine le_of_mul_le_mul_left (main.trans (le_of_eq ?_)) c0
  ring

end LowerBounds.Joint
