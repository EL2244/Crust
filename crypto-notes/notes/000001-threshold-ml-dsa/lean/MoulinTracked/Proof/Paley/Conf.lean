import MoulinTracked.Proof.Paley.Defs

open MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace MoulinTracked.Proof.Paley

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure IsConference (C : Matrix ι ι ℝ) : Prop where
  diag : ∀ i, C i i = 0
  off : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1
  skew : Cᵀ = -C
  gram : C * Cᵀ = ((Fintype.card ι : ℝ) - 1) • (1 : Matrix ι ι ℝ)

def confMix (a : ℝ) (C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (√((Fintype.card ι : ℝ) - 1 + a ^ 2))⁻¹ • (a • (1 : Matrix ι ι ℝ) + C)

lemma n0_pos (hN : 2 ≤ Fintype.card ι) (a : ℝ) : 0 < (Fintype.card ι : ℝ) - 1 + a ^ 2 := by
  have h : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  nlinarith [sq_nonneg a]

theorem confMix_orth (hN : 2 ≤ Fintype.card ι) {C : Matrix ι ι ℝ} (hC : IsConference C) (a : ℝ) :
    IsOrth (confMix a C) := by
  have hp := n0_pos hN a
  have hg : C * C = -(((Fintype.card ι : ℝ) - 1) • (1 : Matrix ι ι ℝ)) := by
    rw [← hC.gram, hC.skew, Matrix.mul_neg, neg_neg]
  have hs : (√((Fintype.card ι : ℝ) - 1 + a ^ 2))⁻¹ * (√((Fintype.card ι : ℝ) - 1 + a ^ 2))⁻¹ *
      ((Fintype.card ι : ℝ) - 1 + a ^ 2) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have key : (a • (1 : Matrix ι ι ℝ) + -C) * (a • (1 : Matrix ι ι ℝ) + C) =
      ((Fintype.card ι : ℝ) - 1 + a ^ 2) • (1 : Matrix ι ι ℝ) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, hg, neg_neg]
    module
  unfold IsOrth confMix
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    hC.skew, Matrix.smul_mul, Matrix.mul_smul, key, smul_smul, smul_smul, hs, one_smul]

lemma confMix_sq (hN : 2 ≤ Fintype.card ι) {C : Matrix ι ι ℝ} (hC : IsConference C) (a : ℝ)
    (i k : ι) : confMix a C i k ^ 2 =
      (1 + (a ^ 2 - 1) * if i = k then 1 else 0) / ((Fintype.card ι : ℝ) - 1 + a ^ 2) := by
  have hp := n0_pos hN a
  simp only [confMix, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, mul_pow,
    inv_pow, Real.sq_sqrt hp.le]
  rw [div_eq_inv_mul]
  congr 1
  by_cases h : i = k
  · subst h; simp [hC.diag]
  · rcases hC.off i k h with e | e <;> simp [h, e]

section Paley

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

def paley : Matrix (Option F) (Option F) ℝ := fun x y =>
  match x, y with
  | none, none => 0
  | none, some _ => 1
  | some _, none => -1
  | some x, some y => (quadraticChar F (y - x) : ℤ)

variable {F}

lemma ringChar_ne (h : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  intro h2
  have := FiniteField.even_card_iff_char_two.1 h2
  omega

lemma chi_neg_one (h : Fintype.card F % 4 = 3) : quadraticChar F (-1) = -1 := by
  rw [quadraticChar_neg_one (ringChar_ne h), ZMod.χ₄_nat_three_mod_four h]

lemma chi_shift_sum (h : Fintype.card F % 4 = 3) (x : F) : ∑ y, quadraticChar F (y - x) = 0 := by
  rw [← quadraticChar_sum_zero (ringChar_ne h)]
  exact Equiv.sum_comp (Equiv.subRight x) (fun y => quadraticChar F y)

lemma chi_corr (h : Fintype.card F % 4 = 3) {x x' : F} (hx : x ≠ x') :
    ∑ y, quadraticChar F (y - x) * quadraticChar F (y - x') = -1 := by
  have hd : x' - x ≠ 0 := sub_ne_zero.2 hx.symm
  have hJ := jacobiSum_nontrivial_inv (quadraticChar_ne_one (ringChar_ne h))
  rw [(quadraticChar_isQuadratic F).inv, jacobiSum, chi_neg_one h] at hJ
  rw [← Equiv.sum_comp ((Equiv.mulLeft₀ (x' - x) hd).trans (Equiv.addRight x))]
  have e : ∀ t : F, quadraticChar F ((x' - x) * t + x - x) * quadraticChar F ((x' - x) * t + x - x') =
      -(quadraticChar F t * quadraticChar F (1 - t)) := fun t => by
    have e1 : (x' - x) * t + x - x = (x' - x) * t := by ring
    have e2 : (x' - x) * t + x - x' = (x' - x) * (-1 * (1 - t)) := by ring
    rw [e1, e2, map_mul, map_mul, map_mul, chi_neg_one h]
    have := quadraticChar_sq_one hd
    linear_combination (-(quadraticChar F t * quadraticChar F (1 - t))) * this
  simp only [Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.coe_addRight, e, Finset.sum_neg_distrib,
    hJ]
  norm_num

lemma chi_self (x : F) :
    ∑ y, quadraticChar F (y - x) * quadraticChar F (y - x) = (Fintype.card F : ℤ) - 1 := by
  have e : ∀ y, quadraticChar F (y - x) * quadraticChar F (y - x) =
      1 - if x = y then 1 else 0 := fun y => by
    by_cases hy : x = y
    · subst hy; simp
    · rw [← sq, quadraticChar_sq_one (sub_ne_zero.2 (Ne.symm hy))]; simp [hy]
  simp only [e]
  simp [Finset.sum_sub_distrib]

theorem paley_isConference (h : Fintype.card F % 4 = 3) : IsConference (paley F) where
  diag := by rintro (_ | x) <;> simp [paley]
  off := by
    rintro (_ | x) (_ | y) hxy
    · exact absurd rfl hxy
    · left; rfl
    · right; rfl
    · have : y - x ≠ 0 := sub_ne_zero.2 fun e => hxy (by rw [e])
      rcases quadraticChar_dichotomy this with e | e <;> simp [paley, e]
  skew := by
    ext (_ | x) (_ | y) <;> simp only [Matrix.transpose_apply, Matrix.neg_apply, paley]
    · simp
    · simp
    · have : x - y = -1 * (y - x) := by ring
      rw [this, map_mul, chi_neg_one h]; push_cast; ring
  gram := by
    ext (_ | x) (_ | x') <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option, paley,
        Matrix.smul_apply, Matrix.one_apply, Fintype.card_option, smul_eq_mul]
    · simp
    · have := congrArg (Int.cast : ℤ → ℝ) (chi_shift_sum h x')
      push_cast at this
      simpa using this
    · have := congrArg (Int.cast : ℤ → ℝ) (chi_shift_sum h x)
      push_cast at this
      simpa using this
    · by_cases hx : x = x'
      · subst hx
        have := congrArg (Int.cast : ℤ → ℝ) (chi_self x)
        push_cast at this
        rw [this]; simp
      · have := congrArg (Int.cast : ℤ → ℝ) (chi_corr h hx)
        push_cast at this
        rw [this]; simp [hx]

end Paley

instance : Fact (Nat.Prime 3079) := ⟨by norm_num⟩

end MoulinTracked.Proof.Paley
