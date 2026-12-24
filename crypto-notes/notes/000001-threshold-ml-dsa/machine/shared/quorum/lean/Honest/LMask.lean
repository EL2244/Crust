import Model.RO.RParty
/-! Masks name their lists. -/
namespace Threshold.Moulin.Hon
open E2E E2E.RO

theorem bit_add : ∀ a, a < 8 → ∀ s, s < 256 → s.testBit a = false →
    2 ^ a + s < 256 ∧ ∀ b, b < 8 → (2 ^ a + s).testBit b = (b == a || s.testBit b) := by decide +kernel
abbrev pows (l : List E2E.Id) : Nat := (l.map fun j => 2 ^ (j.val % 8)).sum
theorem bits_sum (n : Nat) : ∀ l : List E2E.Id, l.Nodup → (∀ j ∈ l, j.val / 8 = n) →
    pows l < 256 ∧ ∀ b, b < 8 → ((pows l).testBit b = true ↔ ∃ j ∈ l, j.val % 8 = b)
  | [], _, _ => ⟨by decide, fun b _ => by simp [pows]⟩
  | a :: l, nd, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    obtain ⟨i1, i2⟩ := bits_sum n l n2 fun j hj => h j (List.mem_cons_of_mem _ hj)
    have lt : a.val % 8 < 8 := Nat.mod_lt _ (by decide)
    have no : (pows l).testBit (a.val % 8) = false := Bool.eq_false_iff.2 fun c => by
      obtain ⟨j, hj, e⟩ := (i2 _ lt).1 c
      have u := h j (List.mem_cons_of_mem _ hj)
      have v := h a (List.mem_cons_self ..)
      have : j = a := Fin.ext (by omega)
      exact n1 (this ▸ hj)
    obtain ⟨b1, b2⟩ := bit_add _ lt _ i1 no
    rw [show pows (a :: l) = 2 ^ (a.val % 8) + pows l from List.sum_cons]
    refine ⟨b1, fun b hb => ?_⟩
    rw [b2 b hb, Bool.or_eq_true, i2 b hb, beq_iff_eq]
    constructor
    · rintro (e | ⟨j, hj, e⟩)
      · exact ⟨a, List.mem_cons_self .., e.symm⟩
      · exact ⟨j, List.mem_cons_of_mem _ hj, e⟩
    · rintro ⟨j, hj, e⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact .inl e.symm
      · exact .inr ⟨j, hj, e⟩
theorem mask_len (l : List E2E.Id) : (maskOf l).length = 16 := by simp [maskOf, tab]
theorem mask_bytes {l : List E2E.Id} (nd : l.Nodup) : ∀ x ∈ maskOf l, x < 256 := fun x hx => by
  unfold maskOf tab at hx
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
  exact (bits_sum n _ (nd.filter _) fun j hj => of_decide_eq_true (List.mem_filter.1 hj).2).1
theorem mask_bit {l : List E2E.Id} (nd : l.Nodup) {i : E2E.Id} (hi : i.val < 128) :
    ((maskOf l).getD (i.val / 8) 0).testBit (i.val % 8) = true ↔ i ∈ l := by
  have lt : i.val / 8 < 16 := by omega
  have e : (maskOf l).getD (i.val / 8) 0 = pows (l.filter (·.val / 8 = i.val / 8)) := by
    unfold maskOf tab
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range lt]; rfl
  rw [e, (bits_sum (i.val / 8) _ (nd.filter _) fun j hj => of_decide_eq_true (List.mem_filter.1 hj).2).2 _ (Nat.mod_lt _ (by decide))]
  constructor
  · rintro ⟨j, hj, u⟩
    have v : j.val / 8 = i.val / 8 := of_decide_eq_true (List.mem_filter.1 hj).2
    have : j = i := Fin.ext (by omega)
    exact this ▸ (List.mem_filter.1 hj).1
  · exact fun c => ⟨i, List.mem_filter.2 ⟨c, decide_eq_true rfl⟩, rfl⟩
theorem mem_mask {l : List E2E.Id} (nd : l.Nodup) (lo : ∀ j ∈ l, j.val < 128) (a b : Bytes) (i : E2E.Id) :
    i ∈ inMask (a ++ (maskOf l ++ b)) a.length ↔ i ∈ l := by
  have e : i.val < 128 → (a ++ (maskOf l ++ b)).getD (a.length + i.val / 8) 0 = (maskOf l).getD (i.val / 8) 0 := fun c => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [mask_len]; omega)]
  unfold inMask
  rw [List.mem_filter, decide_eq_true_iff]
  constructor
  · rintro ⟨-, c, d⟩
    rw [e c] at d; exact (mask_bit nd c).1 d
  · exact fun c => ⟨List.mem_finRange _, lo i c, by rw [e (lo i c)]; exact (mask_bit nd (lo i c)).2 c⟩
/-- A list of enough holders is a quorum for A at each place. -/
theorem wide_of {U : Setup} {hd : E2E.Head} {ms : Bytes} {V A L : List E2E.Id} (nd : V.Nodup) (sub : V ⊆ (U.par hd).S) (hL : V ⊆ L)
    (hA : ∀ i, i ∈ A → i ∈ inMask ms 16) (h1 : (U.com hd.desc).need (U.par hd).S.length ≤ V.length)
    (h2 : (U.com hd.desc).t ≤ (V.filter (· ∈ A)).length) (i : E2E.Id) : Wide U hd i ms L := by
  refine ⟨Nat.le_trans h1 (nd.length_le_of_subset fun j hj => ?_), Nat.le_trans h2 (List.Nodup.length_le_of_subset (nd.filter _) fun j hj => ?_)⟩
  · exact List.mem_filter.2 ⟨sub hj, decide_eq_true (.inr (hL hj))⟩
  · obtain ⟨a, b⟩ := List.mem_filter.1 hj
    exact List.mem_filter.2 ⟨List.mem_filter.2 ⟨sub a, decide_eq_true (.inr (hL a))⟩, decide_eq_true (hA j (of_decide_eq_true b))⟩
end Threshold.Moulin.Hon
