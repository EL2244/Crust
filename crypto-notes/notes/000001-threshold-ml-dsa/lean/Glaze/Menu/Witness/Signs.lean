import Glaze.Menu.Proof.Signs

/-! # Signs under normal values: witnesses and controls

The premises hold at 49 places, the number of signs in a challenge of ML-DSA-65. Each control drops one premise on two
places. -/

noncomputable section

namespace Glaze.Menu.Witness

open Matrix Finset

theorem bound_eq {D : ℝ} (hD : 0 < D) : D ^ (-(1 / 2) : ℝ) = (√D)⁻¹ := by
  rw [Real.rpow_neg hD.le, Real.sqrt_eq_rpow]

theorem bound_le {D y : ℝ} (hD : 0 < D) (hy : 0 < y) (h : 1 ≤ D * y ^ 2) : D ^ (-(1 / 2) : ℝ) ≤ y := by
  rw [bound_eq hD, inv_le_comm₀ (Real.sqrt_pos.2 hD) hy]
  refine Real.le_sqrt_of_sq_le ?_
  rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
  exact h

theorem signMean_two (a b c d : ℝ) :
    signMean !![a, b; c, d] = (Real.exp (a + d + (b + c)) + Real.exp (a + d - (b + c))) / 2 := by
  rw [signMean, ← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, signs, dotProduct, mulVec, Fin.sum_univ_two, piFinTwoEquiv_symm_apply]
  simp
  ring_nf

theorem form_two (a b c d : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ !![a, b; c, d] *ᵥ x = a * x 0 ^ 2 + (b + c) * (x 0 * x 1) + d * x 1 ^ 2 := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  ring

theorem self_two {x : Fin 2 → ℝ} (hx : x ≠ 0) : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 ∧ 0 < x 0 ^ 2 + x 1 ^ 2 := by
  refine ⟨by simp [dotProduct, Fin.sum_univ_two, sq], ?_⟩
  by_contra h
  refine hx (funext fun i => ?_)
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  fin_cases i <;> simpa

theorem det_two (a b c d : ℝ) : (1 - (2 : ℝ) • !![a, b; c, d]).det = (1 - 2 * a) * (1 - 2 * d) - 4 * (b * c) := by
  rw [det_fin_two]
  simp
  ring

theorem symm_two (a b d : ℝ) : (!![a, b; b, d]).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- The matrix on 49 places with a zero diagonal and `1/100` at all other entries. -/
def even49 : Matrix (Fin 49) (Fin 49) ℝ := Matrix.of fun i j => if i = j then 0 else 1 / 100

theorem form_even49 (x : Fin 49 → ℝ) : x ⬝ᵥ even49 *ᵥ x = ((∑ i, x i) ^ 2 - ∑ i, x i ^ 2) / 100 := by
  have h : ∀ i, (even49 *ᵥ x) i = ((∑ j, x j) - x i) / 100 := fun i => by
    have : ∀ j, even49 i j * x j = x j / 100 - if i = j then x j / 100 else 0 := fun j => by
      simp only [even49, of_apply]; split_ifs <;> ring
    simp only [mulVec, dotProduct, this, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, ← sum_div]
    ring
  have : ∀ i, x i * (even49 *ᵥ x) i = (x i * (∑ j, x j) - x i ^ 2) / 100 := fun i => by rw [h]; ring
  simp only [dotProduct, this, ← sum_div, sum_sub_distrib, ← sum_mul, sq]

theorem det_even49 : (1 - (2 : ℝ) • even49).det = (51 / 50) ^ 48 / 25 := by
  have : (1 - (2 : ℝ) • even49) = (51 / 50 : ℝ) • (1 + replicateCol Unit (fun _ : Fin 49 => (-1 / 51 : ℝ)) *
      replicateRow Unit (fun _ : Fin 49 => (1 : ℝ))) := by
    ext i j
    by_cases h : i = j <;> simp [even49, Matrix.mul_apply, h] <;> norm_num
  rw [this, det_smul, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]
  norm_num

/-- Two different places have no mean product. -/
theorem sum_signs_mul {n : ℕ} {i j : Fin n} (h : i ≠ j) : ∑ b : Fin n → Bool, signs b i * signs b j = 0 := by
  let flip : (Fin n → Bool) → Fin n → Bool := fun b => Function.update b i (!b i)
  have inv : Function.Involutive flip := fun b => by simp [flip]
  have e := Equiv.sum_comp (inv.toPerm flip) fun b => signs b i * signs b j
  have : ∀ b, signs (inv.toPerm flip b) i * signs (inv.toPerm flip b) j = -(signs b i * signs b j) := fun b => by
    have h1 : signs (flip b) i = -signs b i := by cases hb : b i <;> simp [signs, flip, hb]
    have h2 : signs (flip b) j = signs b j := by simp [signs, flip, h.symm]
    rw [Function.Involutive.coe_toPerm, h1, h2]; ring
  simp only [this, sum_neg_distrib] at e
  linarith

theorem sum_form {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, M i i = 0) :
    ∑ b : Fin n → Bool, signs b ⬝ᵥ M *ᵥ signs b = 0 := by
  simp only [dotProduct, mulVec, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  by_cases h : i = j
  · simp [h, hd]
  · have : ∀ b : Fin n → Bool, signs b i * (M i j * signs b j) = M i j * (signs b i * signs b j) := fun b => by ring
    simp only [this, ← mul_sum, sum_signs_mul h, mul_zero]

theorem one_lt_signMean {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, M i i = 0) (b₀ : Fin n → Bool)
    (h : signs b₀ ⬝ᵥ M *ᵥ signs b₀ ≠ 0) : 1 < signMean M := by
  rw [signMean, lt_div_iff₀ (by positivity)]
  have : ∑ b : Fin n → Bool, (signs b ⬝ᵥ M *ᵥ signs b + 1) < ∑ b : Fin n → Bool, Real.exp (signs b ⬝ᵥ M *ᵥ signs b) :=
    sum_lt_sum (fun _ _ => Real.add_one_le_exp _) ⟨b₀, mem_univ _, Real.add_one_lt_exp h⟩
  rw [sum_add_distrib, sum_form hd] at this
  simpa using this

/-- Witness: at 49 places with a zero diagonal and `1/100` off it the premises hold, the mean is over 1 and the bound is at most 3.11. -/
theorem signs_met : even49.IsSymm ∧ (∀ i, 0 ≤ even49 i i) ∧ UnderHalf even49 ∧ 1 < signMean even49 ∧
    (1 - (2 : ℝ) • even49).det ^ (-(1 / 2) : ℝ) ≤ 3.11 := by
  refine ⟨IsSymm.ext fun i j => by simp [even49, eq_comm], fun i => by simp [even49], fun x hx => ?_, ?_, ?_⟩
  · have h1 : (∑ i, x i) ^ 2 ≤ 49 * ∑ i, x i ^ 2 := by simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := x)
    have h2 : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, by have : x i ≠ 0 := hi; positivity⟩
    have h3 : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp only [dotProduct, sq]
    rw [form_even49, h3]
    linarith
  · refine one_lt_signMean (fun i => by simp [even49]) (fun _ => true) ?_
    rw [form_even49]
    simp [signs]
    norm_num
  · rw [det_even49]
    exact bound_le (by positivity) (by norm_num) (by norm_num)

/-- Witness: on two places with a zero diagonal and `1/10` off it the premises hold, the mean is at least 1.02 and the bound is at most 1.0207. -/
theorem signs_close : let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 10; 1 / 10, 0]
    M.IsSymm ∧ (∀ i, 0 ≤ M i i) ∧ UnderHalf M ∧ 1.02 ≤ signMean M ∧ (1 - (2 : ℝ) • M).det ^ (-(1 / 2) : ℝ) ≤ 1.0207 := by
  refine ⟨symm_two _ _ _, fun i => by fin_cases i <;> simp, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := self_two hx
    rw [form_two, h1]
    nlinarith [sq_nonneg (x 0 - x 1)]
  · rw [signMean_two]
    have h := Real.sum_le_exp_of_nonneg (x := 1 / 5) (by norm_num) 5
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h
    have hE := Real.exp_pos (1 / 5 : ℝ)
    have e1 : (0 : ℝ) + 0 + (1 / 10 + 1 / 10) = 1 / 5 := by norm_num
    have e2 : (0 : ℝ) + 0 - (1 / 10 + 1 / 10) = -(1 / 5) := by norm_num
    rw [e1, e2, Real.exp_neg]
    have : 2.04 - Real.exp (1 / 5) ≤ (Real.exp (1 / 5 : ℝ))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hE]
      norm_num at h
      nlinarith
    linarith
  · rw [det_two]
    exact bound_le (by norm_num) (by norm_num) (by norm_num)

/-- Control: a symmetric matrix with `2M ≺ 1` and a negative diagonal has a mean over the bound. -/
theorem diagonal_needed : let M : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 2; 2, -2]
    M.IsSymm ∧ UnderHalf M ∧ 0 < (1 - (2 : ℝ) • M).det ∧ (1 - (2 : ℝ) • M).det ^ (-(1 / 2) : ℝ) < signMean M := by
  refine ⟨symm_two _ _ _, fun x hx => ?_, by rw [det_two]; norm_num, ?_⟩
  · obtain ⟨h1, h2⟩ := self_two hx
    rw [form_two, h1]
    nlinarith [sq_nonneg (x 0 - x 1)]
  · rw [det_two, signMean_two]
    refine (bound_le (y := 1 / 3) (by norm_num) (by norm_num) (by norm_num)).trans_lt ?_
    have e : (-2 : ℝ) + -2 + (2 + 2) = 0 := by norm_num
    rw [e, Real.exp_zero]
    calc (1 / 3 : ℝ) < (1 + 0) / 2 := by norm_num
      _ ≤ _ := by gcongr; exact (Real.exp_pos _).le

/-- Control: a matrix with a zero diagonal and `2M ≺ 1` that is not symmetric has a mean over the bound. -/
theorem signs_symmetry_needed : let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    (∀ i, 0 ≤ M i i) ∧ UnderHalf M ∧ 0 < (1 - (2 : ℝ) • M).det ∧ (1 - (2 : ℝ) • M).det ^ (-(1 / 2) : ℝ) < signMean M := by
  refine ⟨fun i => by fin_cases i <;> simp, fun x hx => ?_, by rw [det_two]; norm_num, ?_⟩
  · obtain ⟨h1, h2⟩ := self_two hx
    rw [form_two, h1]
    linarith
  · rw [det_two, signMean_two]
    refine (bound_le (y := 1 / 2) (by norm_num) (by norm_num) (by norm_num)).trans_lt ?_
    norm_num

/-- Control: the unit matrix on two places is symmetric with a positive diagonal and `det(1 - 2M) > 0`, and its mean is over the bound. -/
theorem under_needed : let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
    M.IsSymm ∧ (∀ i, 0 ≤ M i i) ∧ 0 < (1 - (2 : ℝ) • M).det ∧ (1 - (2 : ℝ) • M).det ^ (-(1 / 2) : ℝ) < signMean M := by
  refine ⟨symm_two _ _ _, fun i => by fin_cases i <;> simp, by rw [det_two]; norm_num, ?_⟩
  rw [det_two, signMean_two]
  refine (bound_le (y := 1) (by norm_num) (by norm_num) (by norm_num)).trans_lt ?_
  have := Real.add_one_le_exp (2 : ℝ)
  have e1 : (1 : ℝ) + 1 + (0 + 0) = 2 := by norm_num
  have e2 : (1 : ℝ) + 1 - (0 + 0) = 2 := by norm_num
  rw [e1, e2]
  linarith

end Glaze.Menu.Witness

end
