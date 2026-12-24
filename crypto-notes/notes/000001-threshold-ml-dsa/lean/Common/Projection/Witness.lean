import Common.Projection.Main
/-! # The projection lemma: witnesses and a control

The hypotheses can be met at the sizes of Graupel's check, and the constant 0.54109 cannot fall to 0.49: with one row,
a vector of one coordinate has its image 0 with chance 1/2. An offset chosen after the matrix passes always. -/
noncomputable section
namespace Common.Projection
open Classical
open scoped ENNReal

/-- At the first chain prime of Graupel's modulus and the bound on a group's error, one coordinate meets the
hypotheses. -/
theorem met : ∃ v : Fin 1 → ℤ, (0 : ℝ) < 42193 ∧ 4 * (42193 : ℝ) ≤ (232798721 : ℕ) ∧
    (42193 : ℝ) ^ 2 ≤ ((normSq 232798721 v : ℤ) : ℝ) := by
  refine ⟨fun _ => 42193, by norm_num, by norm_num, ?_⟩
  have : normSq 232798721 (fun _ : Fin 1 => (42193 : ℤ)) = 42193 ^ 2 := by decide
  rw [this]; norm_num

theorem quarters : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

theorem image_one (i : Fin 4) :
    normSq 4 (image (fun (_ : Fin 1) (_ : Fin 1) => i) (fun _ : Fin 1 => (1 : ℤ)) (fun _ => 0)) =
      if i.val < 2 then 0 else 1 := by
  fin_cases i <;> decide

/-- One row moves a vector of one coordinate to 0 with chance 1/2. -/
theorem half_shrinks : shrinks 1 4 0 1 (fun _ : Fin 1 => (1 : ℤ)) (fun _ => 0) = 2⁻¹ := by
  unfold shrinks mean
  rw [tsum_fintype]
  let e : (Fin 1 → Fin 1 → Fin 4) ≃ Fin 4 := (Equiv.funUnique (Fin 1) _).trans (Equiv.funUnique (Fin 1) _)
  rw [← e.symm.sum_comp]
  have he : ∀ i : Fin 4, e.symm i = fun _ _ => i := fun i => rfl
  simp only [he, image_one, PMF.uniformOfFintype_apply, Fin.sum_univ_four]
  norm_num
  exact quarters

/-- The control: the bound fails with 0.49 in place of 0.54109. -/
theorem control : ¬ ClaimAt (49 / 100) := by
  intro h
  have := h 1 0 1 (Fin 1) 4 (fun _ => 1) (fun _ => 0) (by norm_num) le_rfl (by norm_num) (by
    have : normSq 4 (fun _ : Fin 1 => (1 : ℤ)) = 1 := by decide
    rw [this]; norm_num)
  rw [half_shrinks] at this
  simp only [mul_zero, Real.exp_zero, one_mul, pow_one] at this
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  rw [h2, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this

/-- The least ratio of modulus to bound in Graupel's check: M is the prime of its MPC and b is above 2^34.5. -/
theorem met_wide : ∃ v : Fin 1 → ℤ, (2 : ℤ) ^ 69 ≤ 24296004000 ^ 2 ∧
    4 * (24296004000 : ℝ) ≤ (16476570255361 : ℕ) ∧ (24296004000 : ℝ) ^ 2 ≤ ((normSq 16476570255361 v : ℤ) : ℝ) := by
  refine ⟨fun _ => 24296004000, by norm_num, by norm_num, ?_⟩
  have : normSq 16476570255361 (fun _ : Fin 1 => (24296004000 : ℤ)) = 24296004000 ^ 2 := by decide
  rw [this]; norm_num

/-- A second control: an offset chosen after the matrix cancels the image of any vector. -/
theorem late_offset {ι κ : Type} [Fintype ι] [Fintype κ] (M : ℕ) (v : ι → ℤ) (u : κ → ι → Fin 4) :
    normSq M (image u v fun r => -∑ i, ternary (u r i) * v i) = 0 := by
  simp [normSq, image]
end Common.Projection
