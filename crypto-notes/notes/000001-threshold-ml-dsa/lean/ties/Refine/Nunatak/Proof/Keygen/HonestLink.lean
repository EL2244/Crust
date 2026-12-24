import Refine.Nunatak.Proof.Keygen.Run
/-! # The bytes of honest messages through relay and the link -/
noncomputable section
namespace Refine.Nunatak.Keygen.Honest
open Classical Finset Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

theorem flat3 (f : Fin 3 → Bytes) : (List.finRange 3).flatMap f = f 0 ++ f 1 ++ f 2 := by
  simp [List.finRange_succ]
theorem part_flat (f : Fin 3 → Bytes) (len : Fin 3 → ℕ) (h : ∀ k, (f k).length = len k) (i : Fin 3) :
    (((List.finRange 3).flatMap f).drop (∑ k with k < i, len k)).take (len i) = f i := by
  obtain rfl : len = fun k => (f k).length := (funext h).symm
  rw [flat3, sum_filter, Fin.sum_univ_three]
  fin_cases i
  · simp
  · simp
  · simp [← List.append_assoc]
theorem length_flat (f : Fin 3 → Bytes) (len : Fin 3 → ℕ) (h : ∀ k, (f k).length = len k) :
    ((List.finRange 3).flatMap f).length = ∑ k, len k := by
  rw [flat3, Fin.sum_univ_three]; simp [h, add_assoc]
variable (wire : ℕ → Party → Party → Bytes)
/-- The reply of party i in round r, and the input of party j at stage s, from the messages wire r i j. -/
def replyOf (r : ℕ) (i : Party) : Bytes := if r < 2 then wire r i (i + 1) else (List.finRange 3).flatMap (wire r i)
def inputOf : ℕ → Party → Bytes
  | 0, _ => []
  | r + 1, j => .ofNat 256 (r + 1) :: (List.finRange 3).flatMap (wire r · j)
variable {wire} {ρ : Roles} {r : ℕ} (len : ∀ i j, (wire r i j).length = messageLength ρ r i j)
include len
theorem relayed_wire (hr : r < 9) (one : r < 2 → ∀ i j, i ≠ j → wire r i j = wire r i (i + 1)) :
    relayed ρ r (.ofFn (replyOf wire r)) = .ok (.ofFn (inputOf wire (r + 1))) := by
  have get (i : Party) : (List.ofFn (replyOf wire r))[i.val]! = replyOf wire r i := by fin_cases i <;> rfl
  unfold relayed relayWith
  simp only [get]
  rw [if_neg (by omega), if_neg, List.ofFn_eq_map]
  · congr 2
    funext j
    simp only [inputOf]
    congr 2
    funext i
    unfold replyOf
    split
    · rename_i h
      by_cases e : i = j
      · have := len i j
        rw [show messageLength ρ r i j = 0 by simp [messageLength, bodyLength, e]] at this ⊢
        simp [List.length_eq_zero_iff.1 this]
      · rw [← one h i j e, ← len]; simp
    · exact part_flat _ _ (len i) j
  · simp only [List.length_ofFn, ne_eq, not_true_eq_false, false_or, not_exists, not_not]
    intro i
    unfold replyOf
    split
    exacts [len _ _, length_flat _ _ (len i)]
variable {H : Hashes} {own : Bytes} {st : State H}
omit len in
theorem padded_padded (i j tag x) : padded H st r i j tag (padded H st r i j tag x) = x := by
  refine List.ext_getElem (by simp [padded]) fun n _ _ => ?_
  simp only [padded, List.getElem_mapIdx]
  refine Fin.ext ?_
  simp only [Fin.xor_val_of_two_pow (w := 8), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
/-- An input of honest messages opens to the bodies. -/
theorem opened_wire (hr : r < 9) (stage : st.stage = r + 1) (roles : st.roles = ρ) (body : Party → Bytes)
    (h : ∀ i, wire r i st.me = if r < 2 ∨ bodyLength ρ r i st.me = 0 then body i else
      padded H st r i st.me (tagOn H st r i st.me (prefixOf H own st r i (body i) ++ body i)) (body i) ++ tagOn H st r i st.me (prefixOf H own st r i (body i) ++ body i)) :
    opened H own st (inputOf wire (r + 1) st.me) = .ok body := by
  subst roles
  have msg (i : Party) : ((inputOf wire (r + 1) st.me).drop (1 + ∑ k with k < i, messageLength st.roles r k st.me)).take
      (messageLength st.roles r i st.me) = wire r i st.me := by
    rw [add_comm]; exact part_flat _ _ (len · st.me) i
  unfold opened openWith
  rw [if_neg (by omega)]
  simp only [stage, Nat.add_sub_cancel, msg]
  rw [if_neg (by simp [inputOf]; omega), if_neg (by
    simp only [inputOf, List.length_cons, length_flat _ _ (len · st.me), add_comm 1, ne_eq, not_true_eq_false,
      not_false_eq_true])]
  split
  · rename_i e; congr 1; funext i; rw [h, if_pos (.inl e)]
  · rename_i e
    have both (i : Party) : let n := messageLength st.roles r i st.me
        padded H st r i st.me ((wire r i st.me).drop (n - 32)) ((wire r i st.me).take (n - 32)) = body i ∧
        (0 < n → (wire r i st.me).drop (n - 32) = tagOn H st r i st.me (prefixOf H own st r i (body i) ++ body i)) := by
      intro n
      have l := len i st.me
      by_cases z : bodyLength st.roles r i st.me = 0
      · have n0 : n = 0 := by simp [n, messageLength, z]
        have := h i
        rw [if_pos (.inr z)] at this
        rw [← this, List.length_eq_zero_iff.1 (l.trans n0)]
        exact ⟨by simp [padded], by omega⟩
      · have := h i
        rw [if_neg (by tauto)] at this
        have t : (tagOn H st r i st.me (prefixOf H own st r i (body i) ++ body i)).length = 32 := by simp [tagOn]
        have k : n - 32 = (padded H st r i st.me (tagOn H st r i st.me (prefixOf H own st r i (body i) ++ body i)) (body i)).length := by
          rw [this, List.length_append, t] at l; omega
        rw [k, this, List.drop_left, List.take_left]
        exact ⟨padded_padded .., fun _ => rfl⟩
    rw [if_pos fun i x => by rw [(both i).1]; exact (both i).2 x]
    exact congrArg _ (funext fun i => (both i).1)

end Refine.Nunatak.Keygen.Honest
