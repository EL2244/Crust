import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Approximate membership. -/
namespace ScanCombinatorics
open Finset

/-- **Approximate membership.** -/
theorem membership_bound {U W : Type*} [Fintype U] [Fintype W] (B a : ℕ)
    (enc : (Fin B → U) → W) (acc : W → Fin B → Finset U)
    (hmem : ∀ x i, x i ∈ acc (enc x) i) (hacc : ∀ w i, (acc w i).card ≤ a) :
    Fintype.card U ^ B ≤ Fintype.card W * a ^ B := by
  classical
  have h := card_eq_sum_card_fiberwise (f := enc) (s := univ) (t := univ) (by simp)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h
  rw [h, ← card_univ]
  refine (sum_le_card_nsmul _ _ (a ^ B) fun w _ => ?_).trans (by simp)
  calc _ ≤ (Fintype.piFinset (acc w)).card := by
        apply card_le_card
        intro x hx
        rw [Fintype.mem_piFinset]
        intro i
        rw [← (mem_filter.mp hx).2]; exact hmem x i
    _ = ∏ i, (acc w i).card := Fintype.card_piFinset _
    _ ≤ a ^ B := (prod_le_pow_card _ _ a fun i _ => hacc w i).trans_eq (by simp)

end ScanCombinatorics
#print axioms ScanCombinatorics.membership_bound
