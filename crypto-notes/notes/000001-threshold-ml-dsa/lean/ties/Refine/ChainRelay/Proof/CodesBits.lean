import Refine.ChainRelay.Proof.CodesVarint
/-! Facts on written numbers and on bitmaps. -/
namespace Refine.ChainRelay.Spec

theorem writeVarint_small {x : ℕ} (h : x < 128) : writeVarint x = [byte x] := by rw [writeVarint, if_pos h]
theorem writeVarint_big {x : ℕ} (h : ¬x < 128) : writeVarint x = byte (x % 128 + 128) :: writeVarint (x / 128) := by
  rw [writeVarint, if_neg h]

/-- The written bytes: all but the last have the top bit, the last gives the top digit, and the digits give x. -/
theorem writeVarint_facts (x : ℕ) : ∃ k, (writeVarint x).length = k + 1 ∧
    (∀ b : Bytes, (writeVarint x ++ b).findIdx? (·.val < 128) = some k) ∧ at? (writeVarint x) k = x / 128 ^ k ∧
    (k = 0 ∨ 128 ^ k ≤ x) ∧ Nat.ofDigits 128 ((writeVarint x).map (·.val % 128)) = x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : x < 128
    · refine ⟨0, by simp [writeVarint_small h], fun b => ?_, ?_, .inl rfl, ?_⟩
      · simp [writeVarint_small h, List.findIdx?_cons, byte_val]; omega
      · simp [writeVarint_small h, at?, byte_val]; omega
      · simp [writeVarint_small h, byte_val]; omega
    · obtain ⟨k, h1, h2, h3, h4, h5⟩ := ih (x / 128) (by omega)
      refine ⟨k + 1, by simp [writeVarint_big h, h1], fun b => ?_, ?_, .inr ?_, ?_⟩
      · have : ¬(x % 128 + 128) % 256 < 128 := by omega
        simp [writeVarint_big h, List.findIdx?_cons, byte_val, this, h2 b]
      · rw [writeVarint_big h, pow_succ', ← Nat.div_div_eq_div_mul, ← h3]; simp [at?]
      · rcases h4 with rfl | h4
        · simp; omega
        · rw [pow_succ]; omega
      · rw [writeVarint_big h, List.map_cons, Nat.ofDigits_cons, h5, byte_val]; simp; omega

theorem readVarint_write {x : ℕ} (hx : x < 2 ^ 64) (a b : Bytes) :
    readVarint (a ++ writeVarint x ++ b) a.length = some (x, (a ++ writeVarint x).length) := by
  obtain ⟨k, h1, h2, h3, h4, h5⟩ := writeVarint_facts x
  have hk : k ≤ 9 := by
    rcases h4 with rfl | h4
    · omega
    · by_contra hc
      have : 128 ^ 10 ≤ 128 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have e : ((a ++ writeVarint x ++ b).drop a.length).take 10 = writeVarint x ++ b.take (10 - (k + 1)) := by
    rw [List.append_assoc, List.drop_left, List.take_append, List.take_of_length_le (by omega), h1]
  have ha : at? (writeVarint x ++ b.take (10 - (k + 1))) k = x / 128 ^ k := by
    rw [← h3]; exact at?_congr (List.getElem?_append_left (by omega))
  refine readVarint_iff.2 ⟨k, by rw [e, h2], ?_, ?_, by simp [h1]; omega⟩
  · rw [e, ha]
    rintro (⟨h0, hz⟩ | ⟨rfl, hz⟩)
    · have := Nat.div_pos (h4.resolve_left (by omega)) (by positivity)
      omega
    · omega
  · rw [e, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), h5]

@[simp] theorem writeBits_length (bits : List Bool) : (writeBits bits).length = (bits.length + 7) / 8 := by
  simp [writeBits]
@[simp] theorem be_length (k x : ℕ) : (be k x).length = k := by simp [be]

theorem bits_lt (l : List Bool) : Nat.ofDigits 2 (l.map Bool.toNat) < 2 ^ l.length := by
  have := Nat.ofDigits_lt_base_pow_length (b := 2) (l := l.map Bool.toNat) (by norm_num) (by
    intro d hd
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hd
    cases b <;> simp)
  simpa using this
theorem bits_testBit (l : List Bool) (j : ℕ) : (Nat.ofDigits 2 (l.map Bool.toNat)).testBit j = l.getD j false := by
  induction l generalizing j with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, Nat.ofDigits_cons]
    cases j with
    | zero => cases b <;> simp [Nat.testBit_zero, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ, List.getD_cons_succ, ← ih j]
      congr 1
      cases b <;> simp; omega

/-- The byte k of a written bitmap. -/
theorem at?_writeBits (bits : List Bool) (b : Bytes) {k : ℕ} (hk : k < (bits.length + 7) / 8) :
    at? (writeBits bits ++ b) k = Nat.ofDigits 2 (((bits.drop (8 * k)).take 8).map Bool.toNat) := by
  rw [at?_congr (List.getElem?_append_left (by simpa using hk)), at?_eq (by simpa using hk)]
  simp only [writeBits, List.getElem_map, List.getElem_range, byte_val]
  have h1 := bits_lt ((bits.drop (8 * k)).take 8)
  have : 2 ^ ((bits.drop (8 * k)).take 8).length ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by simp)
  exact Nat.mod_eq_of_lt (by omega)

theorem readBits_write (bits : List Bool) (b : Bytes) : readBits (writeBits bits ++ b) bits.length = some bits := by
  unfold readBits
  rw [if_neg]
  · congr 1
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [at?_writeBits _ _ (by omega), bits_testBit]
    have : j % 8 < 8 := Nat.mod_lt _ (by norm_num)
    simp [List.getD_eq_getElem?_getD, this, Nat.div_add_mod, h2]
  · rintro (h | ⟨h0, h⟩)
    · simp at h
    · apply h
      rw [at?_writeBits _ _ (by omega)]
      have h1 := bits_lt ((bits.drop (8 * (bits.length / 8))).take 8)
      have : ((bits.drop (8 * (bits.length / 8))).take 8).length = bits.length % 8 := by simp; omega
      rw [this] at h1
      exact Nat.div_eq_of_lt h1

theorem readBits_length {l : Bytes} {n : ℕ} {bits : List Bool} (h : readBits l n = some bits) :
    bits.length = n ∧ (n + 7) / 8 ≤ l.length := by
  unfold readBits at h
  split at h
  · cases h
  · cases h; simp; omega

theorem writeBits_read {l : Bytes} {n : ℕ} {bits : List Bool} (h : readBits l n = some bits) :
    writeBits bits = l.take ((n + 7) / 8) := by
  obtain ⟨h1, h2⟩ := readBits_length h
  unfold readBits at h
  split at h
  · cases h
  rename_i hc
  cases h
  apply List.ext_getElem (by simp; omega)
  intro k a1 a2
  have hk : k < (n + 7) / 8 := by simpa using a1
  apply Aeneas.Std.UScalar.eq_of_val_eq
  rw [← at?_eq a1, ← List.append_nil (writeBits _), at?_writeBits _ _ (by simpa using hk), List.getElem_take,
    ← at?_eq (by omega)]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bits_testBit]
  by_cases hj : j < 8
  · by_cases hn : 8 * k + j < n
    · have e1 : (8 * k + j) / 8 = k := by omega
      have e2 : (8 * k + j) % 8 = j := by omega
      simp [List.getD_eq_getElem?_getD, hj, hn, e1, e2]
    · have e : k = n / 8 := by omega
      have h0 : at? l (n / 8) / 2 ^ (n % 8) = 0 := by
        by_contra h0
        exact hc (.inr ⟨by omega, h0⟩)
      have : at? l k < 2 ^ j := by
        rw [e]
        exact ((Nat.div_eq_zero_iff_lt (by positivity)).1 h0).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [List.getD_eq_getElem?_getD, hj, hn, Nat.testBit_lt_two_pow this]
  · have : at? l k < 2 ^ j :=
      (at?_lt l k).trans_le (show 2 ^ 8 ≤ 2 ^ j from Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [List.getD_eq_getElem?_getD, hj, Nat.testBit_lt_two_pow this]

end Refine.ChainRelay.Spec
