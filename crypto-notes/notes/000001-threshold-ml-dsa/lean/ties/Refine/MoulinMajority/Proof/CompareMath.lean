import Refine.MoulinMajority.Proof.Batch.Opens
open MoulinMajority
/-! # One step of comparisons, place by place -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof
variable {S : Type} [AddCommGroup S] [Module Moulin.Fp S] [One S]

theorem segments_getD (x : MoulinMajority.Num S) (k : ℕ) {j : ℕ} (hj : j < x.g) : (x.segments k).getD j 0 = let i := x.g - 1 - j
    (onDigit (fun d => if d < k / 4 ^ i % 4 then 1 else 0) (x.bits (2 * i)) (x.bits (2 * i + 1)) (x.pairs i),
     onDigit (fun d => if d = k / 4 ^ i % 4 then 1 else 0) (x.bits (2 * i)) (x.bits (2 * i + 1)) (x.pairs i)) := by
  rw [List.getD_eq_getElem _ _ (by simpa [Num.segments] using hj)]
  simp only [Num.segments, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
/-- The claims on the segments 2 j and 2 j + 1. -/
def pairClaims (l : List (S × S)) (j : ℕ) : List (Relation S) :=
  timesClaim (l.getD (2 * j) 0).2 (l.getD (2 * j + 1) 0).1 ::
    if 2 * j + 2 = l.length then [] else [timesClaim (l.getD (2 * j) 0).2 (l.getD (2 * j + 1) 0).2]
theorem roundClaims_eq : ∀ l : List (S × S), roundClaims l = (List.range (l.length / 2)).flatMap (pairClaims l)
  | [] | [_] => by simp [roundClaims]
  | [_, _] => by simp [roundClaims, pairClaims]
  | x :: y :: z :: l => by
    have e : (x :: y :: z :: l).length / 2 = (z :: l).length / 2 + 1 := by simp only [List.length_cons]; omega
    rw [e, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, roundClaims, roundClaims_eq (z :: l)]
    · simp only [pairClaims, List.length_cons, Nat.succ_eq_add_one, mul_add, mul_one, List.getD_cons_succ, mul_zero, zero_add,
        List.getD_cons_zero, add_left_inj]
      rw [if_neg (by omega)]
      rfl
    · simp
theorem pairClaims_length (l : List (S × S)) : ∀ j, 2 * j < l.length → ((List.range j).flatMap (pairClaims l)).length = 2 * j
  | 0, _ => rfl
  | j + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append, pairClaims_length l j (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pairClaims]
    rw [if_neg (by omega)]; rfl
theorem roundNext_getD : ∀ (l : List (S × S)) (r : List S) (j : ℕ), j < l.length - l.length / 2 → (roundNext l r).getD j 0 =
    if j < l.length / 2 then ((l.getD (2 * j) 0).1 + r.getD (2 * j) 0, if 2 * j + 2 = l.length then 0 else r.getD (2 * j + 1) 0)
    else l.getD (l.length - 1) 0
  | [], _, _, h => by simp at h
  | [_], _, j, h => by obtain rfl : j = 0 := by simpa using h
                       simp [roundNext]
  | [_, _], _, j, h => by obtain rfl : j = 0 := by simpa using h
                          simp [roundNext]
  | x :: y :: z :: l, r, 0, _ => by
    rw [roundNext, if_pos (by simp only [List.length_cons]; omega), if_neg (by simp only [List.length_cons]; omega)]
    · rfl
    · simp
  | x :: y :: z :: l, r, j + 1, h => by
    simp only [List.length_cons] at h
    rw [roundNext, List.getD_cons_succ, roundNext_getD (z :: l) (r.drop 2) j (by simp only [List.length_cons]; omega)]
    · have e : ∀ m, (r.drop 2).getD m 0 = r.getD (m + 2) 0 := fun m => by simp [List.getD_eq_getElem?_getD, Nat.add_comm]
      simp only [List.length_cons, e, mul_add, mul_one, List.getD_cons_succ, add_left_inj, Nat.add_sub_cancel]
      by_cases c : j < (l.length + 1) / 2
      · rw [if_pos c, if_pos (show j + 1 < (l.length + 1 + 1 + 1) / 2 by omega)]
      · rw [if_neg c, if_neg (show ¬ j + 1 < (l.length + 1 + 1 + 1) / 2 by omega)]
    · simp
/-- The count of products that the first i comparisons take. -/
def usedBy (L : List (List (S × S))) (i : ℕ) : ℕ := ((L.take i).map fun l => l.length - 1).sum
theorem usedBy_succ (L : List (List (S × S))) {i : ℕ} (h : i < L.length) : usedBy L (i + 1) = usedBy L i + ((L.getD i []).length - 1) := by
  rw [usedBy, List.take_succ_eq_append_getElem h, List.map_append, List.sum_append, List.getD_eq_getElem _ _ h]; simp [usedBy]
theorem usedBy_all (L : List (List (S × S))) : usedBy L L.length = (L.map fun l => l.length - 1).sum := by simp [usedBy]
theorem usedBy_le (L : List (List (S × S))) (i : ℕ) : usedBy L i ≤ (L.map fun l => l.length - 1).sum := by
  conv_rhs => rw [← List.take_append_drop i L, List.map_append, List.sum_append]
  exact Nat.le_add_right ..
theorem joinAll_length (L : List (List (S × S))) (r : List S) : (joinAll L r).length = L.length := by
  simpa using congrArg List.length (joinAll_lengths L r)
theorem joinAll_getD : ∀ (L : List (List (S × S))) (r : List S) (i : ℕ), i < L.length →
    (joinAll L r).getD i [] = roundNext (L.getD i []) ((r.drop (usedBy L i)).take ((L.getD i []).length - 1))
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | l :: L, r, i + 1, h => by
    have := joinAll_getD L (r.drop (l.length - 1)) i (by simpa using h)
    simpa [joinAll, cutFor, usedBy] using this
theorem flatMap_take_succ {α β : Type} (f : α → List β) (L : List α) (d : α) {i : ℕ} (h : i < L.length) :
    (L.take (i + 1)).flatMap f = (L.take i).flatMap f ++ f (L.getD i d) := by
  rw [List.take_succ_eq_append_getElem h, List.flatMap_append, List.getD_eq_getElem _ _ h]; simp
theorem taken_length (L : List (List (S × S))) (i : ℕ) : ((L.take i).flatMap roundClaims).length = usedBy L i := tests_length _
end Refine.Moulin
