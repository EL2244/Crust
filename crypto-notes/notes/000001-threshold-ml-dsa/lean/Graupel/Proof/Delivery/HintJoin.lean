import Graupel.Proof.Delivery.HintPlan
/-! # Graupel: the parts of the bound on the hint add up -/
noncomputable section
namespace Graupel.Luck.Hint
open Classical Finset Function Common Graupel.Live
open scoped BigOperators

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_pos {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h

section Abstract
variable {K I Ω : Type} [Fintype K] [Fintype I] [Fintype Ω]
theorem sum_alone (s : K → ℤ) (P : K → Prop) :
    ∑ k, ind ((∀ k' ≠ k, s k < s k') ∧ P k) ≤ ind (∃ k, (∀ k' ≠ k, s k < s k') ∧ P k) := by
  by_cases e : ∃ k, (∀ k' ≠ k, s k < s k') ∧ P k
  · rw [ind_pos e]
    obtain ⟨k, alone, p⟩ := e
    rw [sum_eq_single k (fun j _ ne => ind_neg fun x => lt_asymm (alone j ne) (x.1 k ne.symm)) (by simp), ind_pos ⟨alone, p⟩]
  · rw [ind_neg e]
    exact (sum_eq_zero fun k _ => ind_neg fun x => e ⟨k, x⟩).le
end Abstract

theorem score_eq (D : Rounded) : score D = ((∑ i, pen (place (D i)) : ℕ) : ℤ) := by
  rw [Nat.cast_sum, score, Proof.Signer.score]
  refine sum_congr (Eq.refl _) fun i _ => ?_
  have near : Proof.Sign.row.near = 122 := rfl
  have e : (place (D i)).val = ((D i).val + 512) % 1024 := by
    have : (512 : ZMod (2 ^ 14)).val = 512 := rfl
    rw [place, Fin.val_ofNat, ZMod.val_add, this]
    omega
  rw [near, pen, e, Nat.cast_pow]
  refine congrArg (fun z : ℤ => z ^ 2) ?_
  have := Nat.mod_lt ((D i).val + 512) (show 0 < 1024 by norm_num)
  generalize ((D i).val + 512) % 1024 = x at this
  rcases le_total (x : ℤ) 512 with c | c
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega
theorem fine_le {D D' : Rounded} (h : score D' ≤ score D) : fine D' ≤ coarse D := by
  rw [score_eq, score_eq, Nat.cast_le] at h
  have a : 4 * fine D' ≤ ∑ i, pen (place (D' i)) := by
    rw [fine, mul_sum]; exact sum_le_sum fun i _ => by unfold down; omega
  have b : ∑ i, pen (place (D i)) ≤ 4 * coarse D := by
    rw [coarse, mul_sum]; exact sum_le_sum fun i _ => by unfold up; omega
  omega

end Graupel.Luck.Hint
