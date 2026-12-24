import Glaze.Menu.Statement.Signs

/-! # The mean over the last sign, and the Schur complement -/

noncomputable section

namespace Glaze.Menu

open Matrix Finset

variable {n : ℕ}

/-- The determinant by the last place. -/
theorem det_last (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (h : A (Fin.last n) (Fin.last n) ≠ 0) :
    A.det = A (Fin.last n) (Fin.last n) * (Matrix.of fun i j : Fin n => A i.castSucc j.castSucc -
      A i.castSucc (Fin.last n) * A (Fin.last n) j.castSucc / A (Fin.last n) (Fin.last n)).det := by
  set a := A (Fin.last n) (Fin.last n) with ha
  set S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n => A i.castSucc j.castSucc -
      A i.castSucc (Fin.last n) * A (Fin.last n) j.castSucc / a with hS
  have e1 : ∀ i : Fin n, (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin 1) : Fin (n + 1)) = i.castSucc := fun _ => rfl
  have e2 : ∀ i : Fin 1, (finSumFinEquiv (Sum.inr i : Fin n ⊕ Fin 1) : Fin (n + 1)) = Fin.last n := fun i => by
    rw [Subsingleton.elim i 0]; rfl
  have key : A.submatrix (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)) finSumFinEquiv =
      fromBlocks 1 (Matrix.of fun (i : Fin n) (_ : Fin 1) => A i.castSucc (Fin.last n) / a) 0 1 *
      fromBlocks S 0 (Matrix.of fun (_ : Fin 1) (j : Fin n) => A (Fin.last n) j.castSucc) (Matrix.of fun _ _ : Fin 1 => a) := by
    rw [fromBlocks_multiply]
    ext (i | i) (j | j)
    · simp only [submatrix_apply, e1, fromBlocks_apply₁₁, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, hS, of_apply,
        Fin.sum_univ_one]
      ring
    · simp only [submatrix_apply, e1, e2, fromBlocks_apply₁₂, Matrix.mul_zero, Matrix.add_apply, Matrix.zero_apply,
        Matrix.mul_apply, of_apply, Fin.sum_univ_one]
      field_simp
      simp
    · simp [e1, e2]
    · simp [e2, ha]
  rw [← det_submatrix_equiv_self (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)) A, key, det_mul, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₁₂]
  simp [mul_comm]

/-- The column of the last place. -/
def lastCol (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ := fun i => M i.castSucc (Fin.last n)

/-- The matrix on the other places. -/
def others (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ := M.submatrix Fin.castSucc Fin.castSucc

/-- The new matrix, which gains `2 b bᵀ/(1 - 2d)`. -/
def gained (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  others M + (2 / (1 - 2 * M (Fin.last n) (Fin.last n))) • vecMulVec (lastCol M) (lastCol M)

theorem form_snoc {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsSymm) (x : Fin n → ℝ) (t : ℝ) :
    (Fin.snoc x t : Fin (n + 1) → ℝ) ⬝ᵥ M *ᵥ (Fin.snoc x t : Fin (n + 1) → ℝ) =
      x ⬝ᵥ others M *ᵥ x + 2 * t * (lastCol M ⬝ᵥ x) + M (Fin.last n) (Fin.last n) * t ^ 2 := by
  have hs : ∀ i : Fin n, M (Fin.last n) i.castSucc = M i.castSucc (Fin.last n) := fun i => hM.apply _ _
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, others, lastCol, submatrix_apply, hs,
    mul_add, sum_add_distrib]
  have : ∑ i, x i * (M i.castSucc (Fin.last n) * t) = t * ∑ i, M i.castSucc (Fin.last n) * x i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [this]; ring

theorem self_snoc (x : Fin n → ℝ) (t : ℝ) :
    (Fin.snoc x t : Fin (n + 1) → ℝ) ⬝ᵥ (Fin.snoc x t : Fin (n + 1) → ℝ) = x ⬝ᵥ x + t ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; ring

theorem form_gained (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ gained M *ᵥ x = x ⬝ᵥ others M *ᵥ x + 2 / (1 - 2 * M (Fin.last n) (Fin.last n)) * (lastCol M ⬝ᵥ x) ^ 2 := by
  rw [gained, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, vecMulVec_mulVec, smul_eq_mul]
  congr 2
  simp only [op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm x (lastCol M)]
  ring

theorem room {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsSymm) (hU : UnderHalf M) :
    0 < 1 - 2 * M (Fin.last n) (Fin.last n) := by
  have := hU (Fin.snoc (0 : Fin n → ℝ) 1) fun h => by simpa using congrFun h (Fin.last n)
  rw [form_snoc hM, self_snoc] at this
  simp at this
  linarith

theorem gained_symm {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsSymm) : (gained M).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  simp only [gained, others, Matrix.add_apply, Matrix.smul_apply, submatrix_apply, vecMulVec_apply, hM.apply i.castSucc j.castSucc,
    mul_comm (lastCol M i)]

theorem gained_diag {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsSymm) (hd : ∀ i, 0 ≤ M i i) (hU : UnderHalf M) (i : Fin n) :
    0 ≤ gained M i i := by
  have := room hM hU
  simp only [gained, others, Matrix.add_apply, Matrix.smul_apply, submatrix_apply, vecMulVec_apply, smul_eq_mul]
  exact add_nonneg (hd _) (mul_nonneg (by positivity) (mul_self_nonneg _))

theorem gained_under {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsSymm) (hU : UnderHalf M) : UnderHalf (gained M) := by
  intro x hx
  have ha := room hM hU
  set d := M (Fin.last n) (Fin.last n)
  set β := lastCol M ⬝ᵥ x
  have := hU (Fin.snoc x (2 * β / (1 - 2 * d))) fun h => hx (funext fun i => by simpa using congrFun h i.castSucc)
  rw [form_snoc hM, self_snoc] at this
  rw [form_gained]
  have e : 2 * (2 * (2 * β / (1 - 2 * d)) * β + d * (2 * β / (1 - 2 * d)) ^ 2) - (2 * β / (1 - 2 * d)) ^ 2 =
      2 * (2 / (1 - 2 * d) * β ^ 2) := by
    field_simp; ring
  linarith

theorem det_gained {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsSymm) (hU : UnderHalf M) :
    (1 - (2 : ℝ) • M).det = (1 - 2 * M (Fin.last n) (Fin.last n)) * (1 - (2 : ℝ) • gained M).det := by
  have ha := room hM hU
  have hl : (1 - (2 : ℝ) • M) (Fin.last n) (Fin.last n) = 1 - 2 * M (Fin.last n) (Fin.last n) := by simp
  rw [det_last _ (by rw [hl]; exact ha.ne'), hl]
  congr 2
  ext i j
  have hs : M (Fin.last n) j.castSucc = M j.castSucc (Fin.last n) := hM.apply _ _
  simp only [of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gained, others, lastCol, Matrix.add_apply, submatrix_apply,
    vecMulVec_apply, hs, Matrix.one_apply, Fin.castSucc_inj, (Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last j).ne', if_false]
  field_simp
  ring

/-- A sign gives at most what a normal value gives. -/
theorem one_sign {d : ℝ} (hd : 0 ≤ d) (ha : 0 < 1 - 2 * d) (q β : ℝ) :
    Real.exp (q + 2 * β + d) + Real.exp (q - 2 * β + d) ≤
      2 * ((1 - 2 * d) ^ (-(1 / 2) : ℝ) * Real.exp (q + 2 / (1 - 2 * d) * β ^ 2)) := by
  have h1 : Real.exp d ≤ (1 - 2 * d) ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_def_of_pos ha, Real.exp_le_exp]
    have := Real.log_le_sub_one_of_pos ha
    linarith
  have h2 : Real.cosh (2 * β) ≤ Real.exp (2 / (1 - 2 * d) * β ^ 2) := by
    refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)
    have : 2 ≤ 2 / (1 - 2 * d) := by rw [le_div_iff₀ ha]; linarith
    nlinarith [sq_nonneg β]
  have e : Real.exp (q + 2 * β + d) + Real.exp (q - 2 * β + d) = 2 * (Real.exp d * (Real.exp q * Real.cosh (2 * β))) := by
    rw [Real.cosh_eq, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [e, Real.exp_add]
  have := Real.cosh_pos (2 * β)
  gcongr

theorem signs_snoc (b : Fin n → Bool) (t : Bool) :
    signs (Fin.snoc b t : Fin (n + 1) → Bool) = (Fin.snoc (signs b) (if t then 1 else -1) : Fin (n + 1) → ℝ) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [signs]

theorem sum_snoc (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ b, f b = ∑ b : Fin n → Bool, (f (Fin.snoc b true) + f (Fin.snoc b false)) := by
  rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  rfl

theorem signMean_le {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsSymm) (hd : ∀ i, 0 ≤ M i i) (hU : UnderHalf M) :
    signMean M ≤ (1 - 2 * M (Fin.last n) (Fin.last n)) ^ (-(1 / 2) : ℝ) * signMean (gained M) := by
  unfold signMean
  rw [sum_snoc, div_le_iff₀ (by positivity), mul_assoc, pow_succ, ← mul_assoc (_ / _), div_mul_cancel₀ _ (by positivity),
    sum_mul, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [signs_snoc, signs_snoc, form_snoc hM, form_snoc hM, form_gained]
  have := one_sign (hd (Fin.last n)) (room hM hU) (signs b ⬝ᵥ others M *ᵥ signs b) (lastCol M ⬝ᵥ signs b)
  simp only [if_true, Bool.false_eq_true, if_false]
  calc _ = Real.exp (signs b ⬝ᵥ others M *ᵥ signs b + 2 * (lastCol M ⬝ᵥ signs b) + M (Fin.last n) (Fin.last n)) +
        Real.exp (signs b ⬝ᵥ others M *ᵥ signs b - 2 * (lastCol M ⬝ᵥ signs b) + M (Fin.last n) (Fin.last n)) := by
        congr 2 <;> ring
    _ ≤ _ := this
    _ = _ := by ring

theorem signsClaim : SignsClaim := by
  intro n
  induction n with
  | zero => intro M _ _ _; simp [signMean]
  | succ n ih =>
    intro M hM hd hU
    obtain ⟨h1, h2⟩ := ih (gained M) (gained_symm hM) (gained_diag hM hd hU) (gained_under hM hU)
    have ha := room hM hU
    rw [det_gained hM hU]
    refine ⟨mul_pos ha h1, (signMean_le hM hd hU).trans ?_⟩
    rw [Real.mul_rpow ha.le h1.le]
    exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ha.le _)

end Glaze.Menu

end
