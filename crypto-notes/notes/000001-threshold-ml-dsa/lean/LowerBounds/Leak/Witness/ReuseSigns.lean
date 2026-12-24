import LowerBounds.Leak.Proof.ReuseGauss.Numbers
import LowerBounds.Leak.Witness.ReuseGauss
/-! # Challenges that meet the premises of the count at the sizes of ML-DSA-65

All `2^49` patterns of signs on the first 49 places have `G = 49 Q / 124000²` times the identity, since the products of
signs at two places cancel. So the premises of `Count65` hold for each correlation from `1 / 128` up. -/
set_option maxRecDepth 8000
noncomputable section
namespace LowerBounds.Leak.Gauss.Witness
open Matrix Finset Common
open scoped ENNReal

/-- The challenge with the signs `σ` on the first 49 places. -/
def signs (σ : Fin 49 → Bool) : Poly := fun e => if h : e.val < 49 then (if σ ⟨e, h⟩ then 1 else -1) else 0

theorem card_first : #{e : Fin 256 | e.val < 49} = 49 := by
  simp [Fin.card_filter_val_lt]

theorem signs_mem (σ : Fin 49 → Bool) : signs σ ∈ Ball 49 := by
  simp only [Ball, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun e => ?_, ?_⟩
  · unfold signs
    split_ifs <;> simp
  · rw [← card_first]
    congr 1
    ext e
    rw [mem_filter, mem_filter]
    unfold signs
    split_ifs with h <;> simp [h]

theorem signs_corr (e f : Fin 256) :
    ∑ σ, signs σ e * signs σ f = if e = f ∧ e.val < 49 then 2 ^ 49 else 0 := by
  by_cases he : e.val < 49
  · by_cases h : e = f
    · subst h
      have h1 (σ : Fin 49 → Bool) : signs σ e * signs σ e = 1 := by
        simp only [signs, he, dif_pos]
        split_ifs <;> simp
      simp [h1, he]
    · let fl (σ : Fin 49 → Bool) := Function.update σ ⟨e, he⟩ (!σ ⟨e, he⟩)
      have hfl : Function.Involutive fl := fun σ => by simp [fl]
      have h1 (σ : Fin 49 → Bool) : signs (fl σ) e * signs (fl σ) f = -(signs σ e * signs σ f) := by
        have h2 : signs (fl σ) f = signs σ f := by
          unfold signs
          split_ifs with hf h3 h4 h4 <;> first | rfl | skip
          all_goals
            have : (⟨f, hf⟩ : Fin 49) ≠ ⟨e, he⟩ := fun h' => h (Fin.ext (congrArg Fin.val h').symm)
            simp_all [fl]
        have h3 : signs (fl σ) e = -signs σ e := by
          cases h4 : σ ⟨e, he⟩ <;> simp [signs, he, fl, h4]
        rw [h2, h3, neg_mul]
      have h2 := Equiv.sum_comp hfl.toPerm fun σ => signs σ e * signs σ f
      simp only [Function.Involutive.coe_toPerm, h1, sum_neg_distrib] at h2
      rw [if_neg fun h' => h h'.1]
      omega
  · simp [signs, he]

/-- Multiplication by a monomial keeps inner products of unit vectors. -/
theorem monomial_orth (e : Fin 256) (i k : Fin (5 * 256)) :
    ∑ l : Fin (5 * 256), coef (Pi.single i 1 : Vec 5 ℤ) l.divNat (ix l.modNat - ix e) *
      coef (Pi.single k 1 : Vec 5 ℤ) l.divNat (ix l.modNat - ix e) = if i = k then 1 else 0 := by
  let E : Fin (5 * 256) ≃ Fin (5 * 256) :=
    finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr (Equiv.subRight e)).trans finProdFinEquiv)
  have hp (a : Fin 256) : place (ix a - ix e) = a - e := by
    have ha := a.2
    have he := e.2
    have hv : (a - e).val = (256 - e.val + a.val) % 256 := Fin.val_sub a e
    have hs := val_sub_ix (ix a) e
    rw [ix_val] at hs
    exact Fin.ext (by simp only [place, hs, hv]; omega)
  have h1 (l : Fin (5 * 256)) : coef (Pi.single i 1 : Vec 5 ℤ) l.divNat (ix l.modNat - ix e) *
      coef (Pi.single k 1 : Vec 5 ℤ) l.divNat (ix l.modNat - ix e) =
      (Pi.single i 1 : Vec 5 ℤ) (E l) * (Pi.single k 1 : Vec 5 ℤ) (E l) := by
    have h2 : E l = finProdFinEquiv (l.divNat, l.modNat - e) := rfl
    rw [coef, coef, hp, h2]
    split_ifs <;> ring
  simp only [h1]
  rw [Equiv.sum_comp E fun m => (Pi.single i 1 : Vec 5 ℤ) m * (Pi.single k 1 : Vec 5 ℤ) m]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

theorem signs_sum (i k : Fin (5 * 256)) :
    ∑ σ, ∑ l, scale (signs σ) (Pi.single i 1 : Vec 5 ℤ) l * scale (signs σ) (Pi.single k 1 : Vec 5 ℤ) l =
      if i = k then 2 ^ 49 * 49 else 0 := by
  have h1 (l : Fin (5 * 256)) : ∑ σ, scale (signs σ) (Pi.single i 1 : Vec 5 ℤ) l * scale (signs σ) (Pi.single k 1 : Vec 5 ℤ) l =
      ∑ e : Fin 256, if e.val < 49 then 2 ^ 49 * (coef (Pi.single i 1 : Vec 5 ℤ) l.divNat (ix l.modNat - ix e) *
        coef (Pi.single k 1 : Vec 5 ℤ) l.divNat (ix l.modNat - ix e)) else 0 := by
    simp only [scale_eq, sum_mul_sum, mul_mul_mul_comm (signs _ _)]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_comm]
    simp only [← sum_mul, signs_corr, ite_and, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [sum_comm]
  simp only [h1]
  rw [sum_comm]
  simp only [sum_ite_irrel, sum_const_zero, ← mul_sum, monomial_orth]
  rw [← sum_filter, sum_const, card_first]
  split_ifs <;> norm_num

theorem gram_signs {Q : ℕ} (E : Fin Q ≃ (Fin 49 → Bool)) :
    gram (fun j => mulBy (signs (E j))) = ((2 ^ 49 * 49 / 124000 ^ 2 : ℝ)) • 1 := by
  ext i k
  have h := congrArg (fun x : ℤ => (x : ℝ) / 124000 ^ 2) (signs_sum i k)
  rw [gram, Equiv.sum_comp E fun σ => (mulBy (signs σ))ᵀ * mulBy (signs σ), Matrix.sum_apply]
  simp only [Int.cast_sum, Int.cast_mul, sum_div] at h
  simp only [mul_apply, transpose_apply, mulBy, div_mul_div_comm, ← sq, h, Matrix.smul_apply, one_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- **Witness.** The premises of `Count65` on the challenges can be met, at `Q = 2^49` and for each `χ` with
`1 / 128 ≤ |χ| < 1`. -/
theorem count65_met : ∃ c : Fin (2 ^ 49) → Poly, (∀ j, c j ∈ Ball 49) ∧ (gram fun j => mulBy (c j)).det ≠ 0 ∧
    (∀ i, (gram fun j => mulBy (c j))⁻¹ i i ≤ 1.01 * 124000 ^ 2 / (49 * (2 ^ 49 : ℕ))) ∧
    ∀ χ : ℝ, 1 / 128 ≤ |χ| → 2 ^ 35 ≤ χ ^ 2 * (2 ^ 49 : ℕ) := by
  obtain ⟨E⟩ : Nonempty (Fin (2 ^ 49) ≃ (Fin 49 → Bool)) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  refine ⟨fun j => signs (E j), fun j => signs_mem _, ?_, fun i => ?_, fun χ h => ?_⟩
  · rw [gram_signs, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (by norm_num)
  · rw [gram_signs, inv_smul_one (by norm_num), Matrix.smul_apply, one_apply_eq]
    norm_num
  · have := sq_abs χ
    push_cast
    nlinarith

end LowerBounds.Leak.Gauss.Witness
