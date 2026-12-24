import Aggregate.Inner.Statement.BoolHalf
import Aggregate.Outer.Proof.MessageClaim.Top
open Aggregate.Iop.Inner Aggregate.Iop.MessageClaim

open Finset

namespace Aggregate.Iop.InnerGame

variable {E : Type} [Field E] [CharP E 2]

theorem eqN_eq (n : ℕ) (x : ℕ → E) (j : ℕ) : eqN n x j = eqv n x j :=
  prod_congr rfl fun _ _ => by rw [CharTwo.sub_eq_add]

theorem msgAt_eq (w : ℕ → BitVec 64) (zc : ℕ → E) : MessageClaim.msgAt w zc = Inner.msgAt w zc := by
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun b hb => ?_
  by_cases h : (w i).getLsbD b = true
  swap
  · simp only [h, Bool.false_eq_true, if_false, zero_mul]
  have hb' := mem_range.1 hb
  have e : b + 64 * crOf i + 128 * idxOf i =
      b + 2 ^ 6 * (crOf i + 2 ^ 1 * idxOf i) := by ring
  have hcr : crOf i < 2 ^ 1 := by unfold crOf; split_ifs <;> norm_num
  have hd : (fun k => zc (6 + (1 + k))) = drop 7 zc := funext fun k => by rw [drop, ← add_assoc]
  have hi : idxOf i = if i < 9 then 8 + i else if i < 26 then 32 + (i - 9) else 2 := by
    unfold idxOf; split_ifs <;> omega
  have hc : eqv 1 (fun k => zc (6 + k)) (crOf i) = if i < 26 then zc 6 else 1 + zc 6 := by
    unfold crOf; split_ifs <;> simp [eqv]
  rw [if_pos h, if_pos h, e, show 20 = 6 + (1 + 13) from rfl, eqN_add 6 _ _ _ _ (by omega),
    eqN_add 1 _ _ _ _ hcr, eqN_eq, eqN_eq, eqN_eq, hd, hc, ← hi]
  ring

theorem mm_eq (n : ℕ) (tab : ℕ → ℕ → BitVec 64) (zo zc : ℕ → E) :
    MM n tab zo zc = ∑ j ∈ range (2 ^ n), eqv n zo j * Inner.msgAt (tab j) zc := by
  unfold MM MessageClaim.ext
  exact sum_congr rfl fun j _ => by rw [eqN_eq, ← msgAt_eq]

end Aggregate.Iop.InnerGame
