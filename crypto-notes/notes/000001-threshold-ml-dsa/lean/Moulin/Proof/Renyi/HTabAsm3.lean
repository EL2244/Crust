import Mathlib
import Moulin.Proof.Renyi.HTabMDefs
import Moulin.Proof.Renyi.HTabN

open Finset

namespace Moulin.Proof.Renyi.H.Asm
open Moulin.Proof.Renyi.H.Htab

set_option maxRecDepth 400000 in
lemma N_rev : (Nlit.take (2 * T + 1)).reverse = Nlit.take (2 * T + 1) := by decide +kernel

set_option maxRecDepth 400000 in
lemma N_len : Nlit.length = 2 ^ 15 := by decide +kernel

lemma getD_rev (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.reverse.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by omega),
    List.getElem_reverse]

lemma getD_take (l : List ℕ) (n i : ℕ) (hi : i < n) : (l.take n).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

set_option maxRecDepth 400000 in
lemma N_sym (s : ℕ) (hs : s ≤ 2 * T) : Nlit.getD s 0 = Nlit.getD (2 * T - s) 0 := by
  have hl : (Nlit.take (2 * T + 1)).length = 2 * T + 1 := by
    rw [List.length_take, N_len]; unfold T; norm_num
  have h := congrArg (fun l : List ℕ => l.getD s 0) N_rev
  rw [getD_rev _ _ (by rw [hl]; omega), hl, show 2 * T + 1 - 1 - s = 2 * T - s by omega] at h
  rw [← getD_take Nlit (2 * T + 1) s (by omega), ← getD_take Nlit (2 * T + 1) (2 * T - s) (by omega), h]

lemma central_sum (D : ℕ) (A G : ℕ → ℕ) (LA LG : ℕ) (hLA : LA = 2 * T + 1) (hLG : LG = 2 * D + 1)
    (hsym : ∀ s ≤ 2 * T, A s = A (2 * T - s)) :
    (∑ i ∈ range LA, ∑ j ∈ range LG, ∑ k ∈ range LA,
      if i + j + k = 2 * T + D then A i * G j * A k else 0 : ℕ) =
    ∑ s ∈ range (2 * T + 1), ∑ s' ∈ range (2 * T + 1),
      A s * A s' * (if ((s : ℤ) - s').natAbs ≤ D then G ((D : ℤ) + s' - s).toNat else 0) := by
  subst hLA hLG
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 2 * T := by have := mem_range.1 hi; omega
  rw [sum_comm]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < 2 * T + 1 := mem_range.1 hk
  have hrefl : 2 * T + 1 - 1 - k = 2 * T - k := by omega
  rw [hrefl, ← hsym k (by omega)]
  by_cases hd : ((i : ℤ) - k).natAbs ≤ D
  · rw [if_pos hd]
    have hj : ((D : ℤ) + k - i).toNat < 2 * D + 1 := by omega
    rw [sum_eq_single_of_mem _ (mem_range.2 hj)]
    · rw [if_pos (by omega)]; ring
    · intro j _ hne
      rw [if_neg (by omega)]
  · rw [if_neg hd, mul_zero]
    refine sum_eq_zero fun j hj => ?_
    have := mem_range.1 hj
    rw [if_neg (by omega)]

end Moulin.Proof.Renyi.H.Asm
