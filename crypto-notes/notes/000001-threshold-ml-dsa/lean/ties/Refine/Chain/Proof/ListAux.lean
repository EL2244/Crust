import Refine.Chain.Proof.Encoding
import Consensus.Proof.Bytes
/-! # Lists of signatures as bytes, with no Rust -/
namespace Refine.Chain
open Classical
open _root_.Consensus (Cert be length_be)

namespace Coding

theorem word_testBit (w : ℕ) (P : ℕ → Prop) (b : ℕ) : (word w P).testBit b = true ↔ b < w ∧ P b := by
  induction w with
  | zero => simp [word]
  | succ w ih =>
    have hl := word_lt w P
    rw [word_succ]
    by_cases hp : P w
    · rw [if_pos hp, Nat.add_comm]
      rcases Nat.lt_trichotomy b w with h | rfl | h
      · rw [Nat.testBit_two_pow_add_gt h, ih]
        exact ⟨fun x => ⟨by omega, x.2⟩, fun x => ⟨h, x.2⟩⟩
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hl]
        simp [hp]
      · have : 2 ^ w + word w P < 2 ^ b := by
          have := Nat.pow_le_pow_right (n := 2) (by decide) (show w + 1 ≤ b by omega)
          rw [pow_succ] at this; omega
        rw [Nat.testBit_lt_two_pow this]
        simp; omega
    · rw [if_neg hp, Nat.add_zero, ih]
      refine ⟨fun x => ⟨by omega, x.2⟩, fun x => ⟨?_, x.2⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 x.1 with h | rfl
      · exact h
      · exact absurd x.2 hp

theorem bitmap_length (n : ℕ) (who : List ℕ) : (bitmap n who).length = (n + 7) / 8 := by simp [bitmap]

theorem bitmap_getD {n k : ℕ} (who : List ℕ) (hk : k < (n + 7) / 8) :
    ((bitmap n who).getD k 0).val = word 8 fun b => 8 * k + b ∈ who := by
  have l := word_lt 8 (fun b => 8 * k + b ∈ who)
  have c : (∑ b ∈ Finset.range 8, if 8 * k + b ∈ who then 2 ^ b else 0) = word 8 (fun b => 8 * k + b ∈ who) :=
    Finset.sum_congr rfl fun b _ => by by_cases m : 8 * k + b ∈ who <;> simp only [m, if_true, if_false]
  rw [List.getD_eq_getElem _ _ (by rw [bitmap_length]; exact hk)]
  simp only [bitmap, List.getElem_ofFn, Fin.val_ofNat, c]
  omega

/-- Bit i of the bitmap of a list. -/
def bitAt (l : Common.Bytes) (i : ℕ) : Bool := (l.getD (2 + i / 8) 0).val.testBit (i % 8)
/-- The members below n whose bits are set, in order. -/
def seats (n : ℕ) (l : Common.Bytes) : List ℕ := (List.range (8 * ((n + 7) / 8))).filter fun j => decide (j < n) && bitAt l j

theorem seats_ascend (n : ℕ) (l : Common.Bytes) : (seats n l).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem mem_seats {n i : ℕ} {l : Common.Bytes} : i ∈ seats n l ↔ i < n ∧ bitAt l i = true := by
  simp only [seats, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem bitAt_head {n i : ℕ} (who : List ℕ) (rest : Common.Bytes) (hi : i < 8 * ((n + 7) / 8)) :
    bitAt (be 2 n ++ bitmap n who ++ rest) i = true ↔ i ∈ who := by
  have hk : i / 8 < (n + 7) / 8 := by omega
  have e : (be 2 n ++ bitmap n who ++ rest).getD (2 + i / 8) 0 = (bitmap n who).getD (i / 8) 0 := by
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by rw [length_be]; omega), length_be,
      Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by rw [bitmap_length]; exact hk)]
  unfold bitAt
  rw [e, bitmap_getD who hk, word_testBit, Nat.div_add_mod]
  exact ⟨fun h => h.2, fun h => ⟨Nat.mod_lt _ (by decide), h⟩⟩

/-- A head is fixed by its count and its bits. -/
theorem head_eq {n : ℕ} {who : List ℕ} {l : Common.Bytes} (hl : l.length = 2 + (n + 7) / 8) (h2 : be 2 n = l.take 2)
    (hb : ∀ i < 8 * ((n + 7) / 8), bitAt l i = true ↔ i ∈ who) : l = be 2 n ++ bitmap n who := by
  conv_lhs => rw [← List.take_append_drop 2 l, ← h2]
  congr 1
  apply List.ext_getElem (by rw [List.length_drop, bitmap_length]; omega)
  intro k h1 hk
  rw [bitmap_length] at hk
  apply Fin.ext
  have e := bitmap_getD who hk
  rw [List.getD_eq_getElem _ _ (by rw [bitmap_length]; exact hk)] at e
  rw [e, List.getElem_drop]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Bool.eq_iff_iff, word_testBit]
  by_cases h8 : b < 8
  · have := hb (8 * k + b) (by omega)
    unfold bitAt at this
    rw [show (8 * k + b) / 8 = k by omega, show (8 * k + b) % 8 = b by omega,
      List.getD_eq_getElem _ _ (by omega)] at this
    rw [this]; simp [h8]
  · have : (l[2 + k]'(by omega)).val < 2 ^ b :=
      lt_of_lt_of_le (l[2 + k]'(by omega)).isLt
        (le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ b by omega)))
    rw [Nat.testBit_lt_two_pow this]; simp [h8]

/-- Setting bit i of a byte sets that bit alone. -/
theorem bitAt_set {l : Common.Bytes} {i : ℕ} (h : 2 + i / 8 < l.length) {v : Fin 256}
    (hv : v.val = (l.getD (2 + i / 8) 0).val ||| 2 ^ (i % 8)) (j : ℕ) :
    bitAt (l.set (2 + i / 8) v) j = true ↔ bitAt l j = true ∨ j = i := by
  unfold bitAt
  by_cases c : j / 8 = i / 8
  · rw [c, List.getD_eq_getElem _ _ (by rw [List.length_set]; exact h), List.getElem_set_self, hv, Nat.testBit_or,
      Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff]
    exact or_congr_right (by omega)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
    exact ⟨.inl, fun h => h.elim id fun e => absurd (e ▸ rfl) c⟩

/-- A list with an item at or above a later one does not ascend. -/
theorem not_ascending {a : List ℕ} {j x : ℕ} (hj : j < a.length) (hx : x ∈ a.take j) (hle : a[j] ≤ x) :
    ¬ a.Pairwise (· < ·) := by
  intro hp
  rw [← List.take_append_drop j a, List.pairwise_append] at hp
  have := hp.2.2 x hx a[j] (by rw [List.drop_eq_getElem_cons hj]; exact List.mem_cons_self)
  omega

theorem flat_length {k : ℕ} : ∀ {c : Cert}, (∀ x ∈ c, x.2.length = k) → (c.flatMap (·.2)).length = k * c.length
  | [], _ => by simp
  | x :: c, h => by
    rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
      flat_length fun z hz => h z (List.mem_cons_of_mem _ hz), List.length_cons]; ring

theorem flat_take {k : ℕ} : ∀ {c : Cert} (m : ℕ), (∀ x ∈ c, x.2.length = k) →
    (c.take m).flatMap (·.2) = (c.flatMap (·.2)).take (k * m)
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | x :: c, m + 1, h => by
    have hx := h x List.mem_cons_self
    rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, flat_take m fun z hz => h z (List.mem_cons_of_mem _ hz),
      show k * (m + 1) = x.2.length + k * m by rw [hx]; ring, List.take_length_add_append]

theorem flat_chunk {k : ℕ} : ∀ {c : Cert} (j : ℕ), (∀ x ∈ c, x.2.length = k) → ∀ x ∈ (c.drop j).head?,
    ((c.flatMap (·.2)).drop (k * j)).take k = x.2
  | [], _, _, x, hx => by simp at hx
  | y :: c, 0, h, x, hx => by
    have hy := h y List.mem_cons_self
    obtain rfl : y = x := by simpa using hx
    rw [List.flatMap_cons, Nat.mul_zero, List.drop_zero, ← hy, List.take_left]
  | y :: c, j + 1, h, x, hx => by
    have hy := h y List.mem_cons_self
    rw [List.flatMap_cons, show k * (j + 1) = y.2.length + k * j by rw [hy]; ring, List.drop_length_add_append]
    exact flat_chunk j (fun z hz => h z (List.mem_cons_of_mem _ hz)) x (by simpa using hx)

theorem chunks_join {k : ℕ} (m : ℕ) (t : Common.Bytes) :
    (List.range m).flatMap (fun j => (t.drop (k * j)).take k) = t.take (k * m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.take_add]; simp

variable {n count : ℕ} {l : Common.Bytes} {c : Cert}

theorem listed_bits (h : Listed n count l c) {i : ℕ} (hi : i < 8 * ((n + 7) / 8)) :
    bitAt l i = true ↔ i ∈ c.map (·.1) := by
  rw [h.2.2.2.2]; exact bitAt_head _ _ hi

theorem listed_seats (h : Listed n count l c) : c.map (·.1) = seats n l := by
  refine ascending_eq (List.pairwise_map.2 h.2.2.1) (seats_ascend n l) fun i => ?_
  rw [mem_seats]
  constructor
  · intro hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    have := (h.2.2.2.1 x hx).1
    exact ⟨this, (listed_bits h (by omega)).2 hm⟩
  · exact fun hm => (listed_bits h (by omega)).1 hm.2

theorem seats_length_le (n : ℕ) (l : Common.Bytes) : (seats n l).length ≤ n := by
  have nd : (seats n l).Nodup := (seats_ascend n l).imp Nat.ne_of_lt
  simpa using (List.subperm_of_subset nd (l₂ := List.range n) fun i hi => List.mem_range.2 (mem_seats.1 hi).1).length_le

theorem listed_drop (h : Listed n count l c) : l.drop (2 + (n + 7) / 8) = c.flatMap (·.2) := by
  rw [h.2.2.2.2, encodeList]
  exact List.drop_left' (by rw [List.length_append, length_be, bitmap_length])

theorem listed_shape (h : Listed n count l c) : count ≤ n ∧ l.length = 2 + (n + 7) / 8 + 3309 * count ∧
    be 2 n = l.take 2 ∧ (∀ i, n ≤ i → i < 8 * ((n + 7) / 8) → bitAt l i = false) ∧ (seats n l).length = count := by
  have hs : (seats n l).length = count := by rw [← listed_seats h, List.length_map, h.2.1]
  refine ⟨hs ▸ seats_length_le n l, ?_, ?_, fun i h1 h2 => ?_, hs⟩
  · rw [h.2.2.2.2, encodeList, List.length_append, List.length_append, length_be, bitmap_length,
      flat_length fun x hx => (h.2.2.2.1 x hx).2, h.2.1]
  · rw [h.2.2.2.2, encodeList, List.append_assoc]
    exact (List.take_left' (length_be 2 n)).symm
  · rw [← Bool.not_eq_true, listed_bits h h2]
    intro hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    have := (h.2.2.2.1 x hx).1
    omega

theorem listed_chunk (h : Listed n count l c) (j : ℕ) : ∀ x ∈ (c.drop j).head?, chunk n j l = x.2 := by
  intro x hx
  rw [chunk, ← List.drop_drop, listed_drop h]
  exact flat_chunk j (fun z hz => (h.2.2.2.1 z hz).2) x hx

theorem listed_of (hn : n ≤ 1024) (hl : l.length = 2 + (n + 7) / 8 + 3309 * count) (h2 : be 2 n = l.take 2)
    (hp : ∀ i, n ≤ i → i < 8 * ((n + 7) / 8) → bitAt l i = false) (hs : (seats n l).length = count) :
    ∃ c, Listed n count l c := by
  refine ⟨(seats n l).mapIdx fun j i => (i, chunk n j l), hn, by rw [List.length_mapIdx, hs], ?_, ?_, ?_⟩
  · rw [← List.pairwise_map (f := Prod.fst) (R := (· < ·))]
    have : ((seats n l).mapIdx fun j i => (i, chunk n j l)).map Prod.fst = seats n l := by
      apply List.ext_getElem <;> simp
    rw [this]; exact seats_ascend n l
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hx
    refine ⟨(mem_seats.1 (List.getElem_mem hj)).1, ?_⟩
    have : 3309 * (j + 1) ≤ 3309 * count := Nat.mul_le_mul_left _ (by omega)
    simp only [chunk, List.length_take, List.length_drop]
    omega
  · have e1 : ((seats n l).mapIdx fun j i => (i, chunk n j l)).map (·.1) = seats n l := by
      apply List.ext_getElem <;> simp
    have e2 : ((seats n l).mapIdx fun j i => (i, chunk n j l)).map (·.2) = (List.range count).map fun j => chunk n j l := by
      apply List.ext_getElem <;> simp [hs]
    have e3 : ((seats n l).mapIdx fun j i => (i, chunk n j l)).flatMap (·.2) = l.drop (2 + (n + 7) / 8) := by
      rw [List.flatMap_def, e2, ← List.flatMap_def]
      have := chunks_join (k := 3309) count (l.drop (2 + (n + 7) / 8))
      simp only [List.drop_drop] at this
      rw [List.take_of_length_le (by rw [List.length_drop]; omega)] at this
      exact this
    rw [encodeList, e1, e3]
    conv_lhs => rw [← List.take_append_drop (2 + (n + 7) / 8) l]
    congr 1
    refine head_eq (by rw [List.length_take]; omega) (by rw [List.take_take, h2]; congr 1; omega) fun i hi => ?_
    have e : bitAt (l.take (2 + (n + 7) / 8)) i = bitAt l i := by
      unfold bitAt
      rw [List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getD_eq_getElem _ _ (by omega),
        List.getElem_take]
    rw [e, mem_seats]
    refine ⟨fun hb => ⟨?_, hb⟩, fun hb => hb.2⟩
    by_contra hi'
    rw [hp i (by omega) hi] at hb
    cases hb

theorem listed_take (h : Listed n count l c) {keep : ℕ} :
    be 2 n ++ bitmap n ((c.map (·.1)).take keep) ++ (l.drop (2 + (n + 7) / 8)).take (3309 * keep) =
      encodeList n (c.take keep) := by
  rw [encodeList, listed_drop h, flat_take keep fun x hx => (h.2.2.2.1 x hx).2, List.map_take]

end Coding
end Refine.Chain
