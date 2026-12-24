import Sylvanite.Spec.Math.SpongeOver
/-!
Sponge absorption with an arbitrary state map `f`: whole blocks, single bytes, the padded final state, and word-level
forms `midW` and `padW` at rate 136.
-/
namespace Sylvanite.Over
open Fips202 hiding mid mid_nil absorb absorbed absorb_append absorb_one mid_block length_absorb length_mid mid_snoc absorbed_eq mid_of_dvd mid_rest
open Hash hiding midW midW_len midW_nil midW_snoc padW padW_short

variable {f : KState → KState}

theorem mid_nil (rate : Nat) : mid f rate [] = zeroState := by
  unfold mid absorb
  simp [blocks, xorBlock_nil]

/-- Absorbing whole blocks one after the other. -/
theorem absorb_append {rate : Nat} (hr : 0 < rate) (s : List (BitVec 64)) (p q : List (BitVec 8)) (hp : rate ∣ p.length) :
    absorb f rate s (p ++ q) = absorb f rate (absorb f rate s p) q := by
  obtain ⟨k, hk⟩ := hp
  have h1 : (p ++ q).length / rate = k + q.length / rate := by
    rw [List.length_append, hk, Nat.add_comm, Nat.add_mul_div_left _ _ hr, Nat.add_comm]
  have h2 : p.length / rate = k := by rw [hk, Nat.mul_div_cancel_left _ hr]
  unfold absorb
  rw [h1, h2, blocks_add, List.foldl_append, blocks_take _ _ _ _ (by omega), ← hk, List.drop_left' rfl]

theorem absorb_one {rate : Nat} (hr : 0 < rate) (s : List (BitVec 64)) (b : List (BitVec 8)) (hb : b.length = rate) :
    absorb f rate s b = block f s b := by
  unfold absorb
  rw [hb, Nat.div_self hr]
  simp [blocks, ← hb]

/-- A block more. -/
theorem mid_block {rate : Nat} (hr : 0 < rate) (m b : List (BitVec 8)) (hm : rate ∣ m.length) (hb : b.length = rate) :
    mid f rate (m ++ b) = block f (mid f rate m) b := by
  obtain ⟨k, hk⟩ := hm
  have h2 : m.length / rate = k := by rw [hk, Nat.mul_div_cancel_left _ hr]
  have h1 : (m ++ b).length / rate = k + 1 := by
    rw [List.length_append, hk, hb, ← Nat.mul_succ, Nat.mul_div_cancel_left _ hr]
  unfold mid
  simp only []
  rw [h1, h2, List.take_of_length_le (by rw [List.length_append, hk, hb, Nat.mul_succ]),
    List.drop_of_length_le (by rw [List.length_append, hk, hb, Nat.mul_succ]),
    xorBlock_nil, ← hk, List.take_length, List.drop_length, xorBlock_nil,
    absorb_append hr _ _ _ ⟨k, hk⟩, absorb_one hr _ _ hb]

theorem length_absorb {rate : Nat} (_hr : rate ≤ 200) (p : List Byte) (s : List Word) (hs : s.length = 25) :
    (absorb f rate s p).length = 25 := by
  unfold absorb
  generalize blocks _ _ p = bs
  induction bs generalizing s with
  | nil => exact hs
  | cons b bs ih => exact ih _ (by simp [block, onList])

theorem length_mid {rate : Nat} (hr : rate ≤ 200) (m : List (BitVec 8)) : (mid f rate m).length = 25 := by
  unfold mid
  simp only []
  rw [length_xorBlock, length_absorb hr _ _ rfl]

/-- A byte more. -/
theorem mid_snoc {rate : Nat} (hr0 : 0 < rate) (hr : rate ≤ 200) (m : List (BitVec 8)) (x : BitVec 8) :
    mid f rate (m ++ [x]) =
      if m.length % rate + 1 = rate then onList f (xorByte (mid f rate m) (m.length % rate) x)
      else xorByte (mid f rate m) (m.length % rate) x := by
  have hd := Nat.div_add_mod m.length rate
  have hm := Nat.mod_lt m.length hr0
  have hl : (m.drop (rate * (m.length / rate))).length = m.length % rate := by rw [List.length_drop]; omega
  have ha : (absorb f rate zeroState (m.take (rate * (m.length / rate)))).length = 25 := length_absorb hr _ _ rfl
  have key : xorBlock (absorb f rate zeroState (m.take (rate * (m.length / rate)))) (m.drop (rate * (m.length / rate)) ++ [x]) =
      xorByte (mid f rate m) (m.length % rate) x := by
    rw [xorBlock_snoc _ _ _ (by rw [ha, hl]; omega), hl]; rfl
  by_cases h : m.length % rate + 1 = rate
  · rw [if_pos h, ← key]
    have e : (m ++ [x]).length = rate * (m.length / rate + 1) := by
      rw [List.length_append, List.length_singleton, Nat.mul_succ]; omega
    have e2 : (m ++ [x]).length / rate = m.length / rate + 1 := by rw [e, Nat.mul_div_cancel_left _ hr0]
    have e3 : m ++ [x] = m.take (rate * (m.length / rate)) ++ (m.drop (rate * (m.length / rate)) ++ [x]) := by
      rw [← List.append_assoc, List.take_append_drop]
    conv => lhs; unfold mid
    simp only []
    rw [e2, ← e, List.take_length, List.drop_length, xorBlock_nil, e3,
      absorb_append hr0 _ _ _ ⟨m.length / rate, by rw [List.length_take]; omega⟩,
      absorb_one hr0 _ _ (by rw [List.length_append, hl]; exact h)]
    rfl
  · rw [if_neg h, ← key]
    have e2 : (m ++ [x]).length / rate = m.length / rate := by
      rw [List.length_append, List.length_singleton]
      apply Nat.div_eq_of_lt_le <;> rw [Nat.mul_comm] <;> (try rw [Nat.mul_succ]) <;> omega
    conv => lhs; unfold mid
    simp only []
    rw [e2, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]

/-- The padding: the suffix at the position, 0x80 into the last byte of the block, and the permutation. -/
theorem absorbed_eq {rate : Nat} (hr0 : 0 < rate) (hr : rate ≤ 200) (suffix : BitVec 8) (hs : suffix &&& 0x80#8 = 0#8)
    (m : List (BitVec 8)) :
    absorbed f rate suffix m =
      onList f (xorByte (xorByte (mid f rate m) (m.length % rate) suffix) (rate - 1) 0x80#8) := by
  have hd := Nat.div_add_mod m.length rate
  have hm := Nat.mod_lt m.length hr0
  have hl : (m.drop (rate * (m.length / rate))).length = m.length % rate := by rw [List.length_drop]; omega
  have ha : (absorb f rate zeroState (m.take (rate * (m.length / rate)))).length = 25 := length_absorb hr _ _ rfl
  have hA : ∀ t, t.length = rate - m.length % rate →
      absorb f rate zeroState (m ++ t) = onList f (xorBlock (absorb f rate zeroState (m.take (rate * (m.length / rate))))
        (m.drop (rate * (m.length / rate)) ++ t)) := by
    intro t ht
    have e3 : m ++ t = m.take (rate * (m.length / rate)) ++ (m.drop (rate * (m.length / rate)) ++ t) := by
      rw [← List.append_assoc, List.take_append_drop]
    rw [e3, absorb_append hr0 _ _ _ ⟨m.length / rate, by rw [List.length_take]; omega⟩,
      absorb_one hr0 _ _ (by rw [List.length_append, hl, ht]; omega)]
    rfl
  unfold absorbed pad
  simp only []
  split
  · next h1 =>
    rw [hA _ (by simpa using h1.symm)]
    rw [xorBlock_snoc _ _ _ (by rw [ha, hl]; omega), hl, xorByte_or _ _ _ _ (by rw [length_xorBlock, ha]; omega) hs]
    have : rate - 1 = m.length % rate := by omega
    rw [this]; rfl
  · next h1 =>
    rw [List.append_assoc, List.append_assoc, hA _ (by simp; omega), ← List.append_assoc, ← List.append_assoc,
      xorBlock_snoc _ _ _ (by simp only [List.length_append, List.length_replicate, List.length_singleton, ha, hl]; omega),
      xorBlock_zeros _ _ _ (by simp only [List.length_append, List.length_singleton, ha, hl]; omega),
      xorBlock_snoc _ _ _ (by rw [ha, hl]; omega), hl]
    have : (m.drop (rate * (m.length / rate)) ++ [suffix] ++ List.replicate (rate - m.length % rate - 2) 0#8).length = rate - 1 := by
      simp only [List.length_append, List.length_replicate, List.length_singleton, hl]; omega
    rw [this]; rfl

theorem mid_of_dvd {rate : Nat} (hr : 0 < rate) (P : List (BitVec 8)) (h : rate ∣ P.length) :
    mid f rate P = absorb f rate zeroState P := by
  obtain ⟨k, hk⟩ := h
  have h2 : P.length / rate = k := by rw [hk, Nat.mul_div_cancel_left _ hr]
  unfold mid
  simp only []
  rw [h2, ← hk, List.take_length, List.drop_length, xorBlock_nil]

/-- Less than a block behind whole blocks. -/
theorem mid_rest {rate : Nat} (hr : 0 < rate) (P b : List (BitVec 8)) (h : rate ∣ P.length) (hb : b.length < rate) :
    mid f rate (P ++ b) = xorBlock (mid f rate P) b := by
  obtain ⟨k, hk⟩ := id h
  have h2 : (P ++ b).length / rate = k := by
    rw [List.length_append, hk, Nat.mul_add_div hr, Nat.div_eq_of_lt hb, Nat.add_zero]
  rw [mid_of_dvd hr P h]
  unfold mid
  simp only []
  rw [h2, ← hk, List.take_left' rfl, List.drop_left' rfl]

/-- The state when the message so far is the words `m`. -/
def midW (f : KState → KState) (m : List Word) : List Word := mid f 136 (bytes m)

theorem midW_len (m : List Word) : (midW f m).length = 25 := length_mid (by omega) _

theorem midW_nil : midW f [] = zeroState := mid_nil 136

theorem midW_snoc (m : List Word) (w : Word) :
    midW f (m ++ [w]) = if m.length % 17 + 1 = 17 then onList f (xorW (midW f m) (m.length % 17) w)
      else xorW (midW f m) (m.length % 17) w := by
  obtain ⟨P, b, rfl, hP, hb⟩ : ∃ P b : List Word, m = P ++ b ∧ 17 ∣ P.length ∧ b.length < 17 :=
    ⟨m.take (17 * (m.length / 17)), m.drop (17 * (m.length / 17)), by simp,
      ⟨m.length / 17, by rw [List.length_take]; omega⟩, by rw [List.length_drop]; omega⟩
  have hd : 136 ∣ (bytes P).length := by rw [length_bytes]; omega
  have hm : (P ++ b).length % 17 = b.length := by rw [List.length_append]; omega
  have hl : (mid f 136 (bytes P)).length = 25 := midW_len P
  rw [hm]
  unfold midW
  rw [List.append_assoc, bytes_append P, bytes_append P,
    mid_rest (by omega) _ (bytes b) hd (by rw [length_bytes]; omega), ← xorBlock_word _ _ _ (by omega)]
  split_ifs with c
  · rw [mid_block (by omega) _ _ hd (by rw [length_bytes]; simp; omega)]; rfl
  · rw [mid_rest (by omega) _ _ hd (by rw [length_bytes]; simp; omega)]

/-- The state before the last permutation. -/
def padW (f : KState → KState) (m : List Word) : List Word :=
  xorW (xorW (midW f m) (m.length % 17) 0x1f#64) 16 0x8000000000000000#64

theorem onList_ofFn (s : KState) : onList f (List.ofFn s) = List.ofFn (f s) := by
  unfold onList
  congr 2; funext i
  rw [getD_of_lt _ (by simp), List.getElem_ofFn]

theorem ofFn_foldl (bs : List (List Byte)) (s : KState) :
    List.ofFn (bs.foldl (fun s b => f (xorIn s b)) s) = bs.foldl (block f) (List.ofFn s) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, ih, List.foldl_cons, block, ← ofFn_xorIn, onList_ofFn]

theorem spongeBlock_eq (m : List Byte) (i : Fin 17) :
    spongeBlock f m i = (absorbed f 136 0x1f#8 m).getD i 0 := by
  have : absorbed f 136 0x1f#8 m = _ := (ofFn_foldl (f := f) _ fun _ => 0).symm
  rw [this, getD_of_lt _ (by simp; omega), List.getElem_ofFn]
  rfl

theorem spongeBlock_words (m : List Word) (i : Fin 17) :
    spongeBlock f (bytes m) i = (onList f (padW f m)).getD i 0 := by
  rw [spongeBlock_eq, absorbed_eq (by omega) (by omega) _ (by decide), length_bytes]
  have h1 : 8 * m.length % 136 / 8 = m.length % 17 := by omega
  have h2 : 8 * m.length % 136 % 8 = 0 := by omega
  simp only [xorByte, h1, h2]
  rfl

/-- A message of fewer than 16 words fits one block. -/
theorem padW_short (m : List Word) (h : m.length < 16) : padW f m =
    ((m ++ List.replicate (25 - m.length) 0).set m.length 0x1f#64).set 16 0x8000000000000000#64 := by
  have mid (m : List Word) (h : m.length < 16) : midW f m = m ++ List.replicate (25 - m.length) 0 := by
    induction m using List.reverseRecOn with
    | nil => simp [midW_nil, zeroState]
    | append_singleton m w ih =>
      simp only [List.length_append, List.length_singleton] at h ⊢
      rw [midW_snoc, Nat.mod_eq_of_lt (by omega), if_neg (by omega), ih (by omega), xorW,
        show 25 - m.length = 25 - (m.length + 1) + 1 by omega, List.replicate_succ]
      simp
  have z (k) (hk : m.length ≤ k) : (m ++ List.replicate (25 - m.length) (0 : Word)).getD k 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hk, List.getElem?_replicate]; split <;> rfl
  rw [padW, mid m h, Nat.mod_eq_of_lt (by omega), xorW, xorW, z _ le_rfl, List.getD_eq_getElem?_getD,
    List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD, z _ (by omega)]
  simp

end Sylvanite.Over
