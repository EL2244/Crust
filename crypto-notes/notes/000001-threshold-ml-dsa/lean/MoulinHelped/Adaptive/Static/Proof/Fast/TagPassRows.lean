-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagPassRows`.
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLocalKey
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPlan
import MoulinHelped.Adaptive.Static.Proof.Fast.UpFirstAlg
open MoulinMajority MoulinHelped.Adaptive.Fast
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)

def rowOf (l : List Elt) : Vals := row (l.getD · 0)
theorem masks_row (x : ℕ → Elt) : testMasks (row x) = row fun k => if k ∈ [2, 5, 6, 7] then x k else 0 := by
  rw [testMasks, only_eq]
  refine row_congr fun k hk => ?_
  rw [element_row _ hk]; split_ifs <;> rfl
theorem masks_eq (v : Vals) : testMasks v = row fun k => if k ∈ [2, 5, 6, 7] then element v k else 0 := by
  rw [← testMasks_cut, ← row_element, masks_row]
theorem cut_seven {x : ℕ → Elt} (h : x 7 = 0) : cut (56, 112) (row x) = row x := by
  funext i
  refine Prod.ext ?_ ?_ <;> simp only [cut, row_fst, row_snd] <;> split_ifs <;> first | rfl | omega | skip
  · rw [show i / 8 = 7 by omega, h]; simp
  · rw [show i / 16 = 7 by omega, h]; simp
theorem element_seven {v : Vals} (h : cut (56, 112) v = v) : element v 7 = 0 := by
  rw [← h, element, ← wide_zero]
  exact congrArg wide (skip_cut_self (56, 112) v)
theorem row_of_cut {n : ℕ × ℕ} {v : Vals} (h : cut n v = v) (h1 : n.1 ≤ 64) (h2 : n.2 ≤ 128) : row (element v) = v := by
  rw [row_element, ← h, cut_cut, min_eq_right h1, min_eq_right h2]
def free (x : Loc) (y₆ y₇ : Elt) : Vals := rowOf [x 0, x 1, 0, x 2, x 3, 0, y₆, y₇]
theorem free_add (x x' : Loc) (a b a' b' : Elt) : free (x + x') (a + a') (b + b') = free x a b + free x' a' b' := by
  rw [free, free, free, rowOf, rowOf, rowOf, ← row_add]
  exact row_congr fun k hk => by interval_cases k <;> simp
theorem masks_free (v : Vals) (h : row (element v) = v) (a b : Elt) :
    testMasks v + free ![element v 0, element v 1, element v 3, element v 4, 0, 0, a, b] 0 0 = v := by
  rw [masks_eq, free, rowOf, ← row_add]
  exact Eq.trans (row_congr fun k hk => by interval_cases k <;> simp) h
theorem cat_two (a b : Elt) (z : Vals) : cat (16, 32) 0 z + cat (8, 16) (narrow a) (narrow b) = cat (8, 16) (narrow a) (cat (8, 16) (narrow b) z) := by
  have e : cat (8, 16) (narrow b) 0 = narrow b := by
    conv_rhs => rw [← cat_cut_skip (8, 16) (narrow b), skip_narrow, cut_narrow le_rfl le_rfl]
  rw [← cat_cat_zero (n := (8, 16)) (m := (8, 16)) (by decide), ← cat_add, zero_add, ← e, ← cat_add, zero_add, add_zero, e]
theorem cat_elements (v : Vals) : cat (8, 16) (narrow (element v 0)) (cat (8, 16) (narrow (element v 1)) (skip (16, 32) v)) = v := by
  rw [element_at_zero, narrow_wide, First.cat_cut, element, narrow_wide, First.cat_cut,
    show skip (16, 32) v = skip (8, 16) (skip (8, 16) v) from (skip_skip (8, 16) (8, 16) v).symm]
  exact (congrArg _ ((First.cat_cut ..).symm.trans (cat_cut_skip ..))).trans ((First.cat_cut ..).symm.trans (cat_cut_skip ..))
theorem element_masks_zero (v : Vals) : ∀ k ∈ [0, 1, 3, 4], element (testMasks v) k = 0 := fun k hk => by
  have : k < 8 ∧ k ∉ [2, 5, 6, 7] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; omega
  rw [masks_eq, element_row _ this.1, if_neg this.2]
theorem claims_same {o o' : OutputShares} (h : ∀ x ∈ [Output.key, .tieMask, .macKeys], o x = o' x) (h' : cut (48, 96) (o .tagTest) = cut (48, 96) (o' .tagTest)) :
    tagRelations o = tagRelations o' := by
  simp only [tagRelations, keyWithMasks, h .key (by simp), h .tieMask (by simp), h .macKeys (by simp), triples_congr h']
end MoulinHelped.Adaptive.Tags
