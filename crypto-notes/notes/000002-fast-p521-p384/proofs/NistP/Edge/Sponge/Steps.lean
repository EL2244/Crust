import NistP.Edge.Sponge.Bytes
/-!
# The steps of the code, on the machine

What one turn of the loops of shake256.h (and of the Rust example) does to the 200 bytes of the state and its
position: a byte or eight at a time in and out, and the word-level xors behind them.
-/
namespace NistP.Edge.Sponge
open NistP.Hash

@[simp] theorem mixAt_nil (s : Bytes) (i : Nat) : mixAt s i [] = s := by simp [mixAt]

theorem take_eq (s : Bytes) (pos : Nat) (b : UInt8) :
    Sponge.take ⟨s, pos⟩ b = if pos + 1 = 136 then ⟨perm (mixAt s pos [b]), 0⟩ else ⟨mixAt s pos [b], pos + 1⟩ := by
  simp only [Sponge.take, xorAt_eq]

theorem concat_induction' {motive : Bytes → Prop} (nil : motive [])
    (concat : ∀ bs b, motive bs → motive (bs ++ [b])) (bs : Bytes) : motive bs := by
  have : ∀ cs : Bytes, motive cs.reverse := by
    intro cs
    induction cs with
    | nil => exact nil
    | cons c cs ih => rw [List.reverse_cons]; exact concat _ _ ih
  simpa using this bs.reverse

/-- Bytes that don't fill the block. -/
theorem absorb_short (s : Bytes) (pos : Nat) (w : Bytes) (h : pos + w.length < 136) :
    absorb ⟨s, pos⟩ w = ⟨mixAt s pos w, pos + w.length⟩ := by
  induction w using concat_induction' with
  | nil => simp
  | concat w b ih =>
    simp only [List.length_append, List.length_singleton] at h
    rw [absorb_append, ih (by omega), absorb_cons, absorb_nil, take_eq, ite_eq_right (by omega), mixAt_append]
    simp only [Sponge.mk.injEq, true_and, List.length_append, List.length_singleton]; omega

/-- Bytes that fill the block: then it is permuted. -/
theorem absorb_fill (s : Bytes) (pos : Nat) (w : Bytes) (h : pos + w.length = 136) (hw : w ≠ []) :
    absorb ⟨s, pos⟩ w = ⟨perm (mixAt s pos w), 0⟩ := by
  obtain ⟨v, b, rfl⟩ : ∃ v b, w = v ++ [b] := ⟨w.dropLast, w.getLast hw, (List.dropLast_concat_getLast hw).symm⟩
  simp only [List.length_append, List.length_singleton] at h
  rw [absorb_append, absorb_short s pos v (by omega), absorb_cons, absorb_nil, take_eq, ite_eq_left (by omega), mixAt_append]

theorem ready_of_lt (s : Sponge) (h : s.pos ≠ 136) : s.ready = s := by simp [ready, h]

/-- Bytes out of the block, without a permutation. -/
theorem squeeze_within (s : Bytes) (pos n : Nat) (h : pos + n ≤ 136) (hn : pos < 136 ∨ n = 0) (hs : pos + n ≤ s.length) :
    squeeze ⟨s, pos⟩ n = (window s pos n, ⟨s, pos + n⟩) := by
  induction n generalizing pos with
  | zero => simp [squeeze, window]
  | succ n ih =>
    simp only [squeeze, ready_of_lt ⟨s, pos⟩ (show pos ≠ 136 by omega)]
    rw [ih (pos + 1) (by omega) (by omega) (by omega)]
    simp only [Prod.mk.injEq, and_true, show pos + 1 + n = pos + (n + 1) by omega]
    apply List.ext_getElem?; intro j
    cases j with
    | zero => simp [getElem?_window]; rw [List.getElem?_eq_getElem (by omega)]; rfl
    | succ j => simp [getElem?_window, show pos + 1 + j = pos + (j + 1) by omega]

/-- A step of the loop of squeeze: a new block when the old one is used up, then bytes from it. -/
theorem squeeze_step (s : Sponge) (n : Nat) (hs : s.Out) (h : s.ready.pos + n ≤ 136) (hn : 0 < n) :
    s.squeeze n = (window s.ready.st s.ready.pos n, ⟨s.ready.st, s.ready.pos + n⟩) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hl := hs.ready.1
  simp only [squeeze]
  rw [squeeze_within _ _ _ (by omega) (by omega) (by omega)]
  simp only [Prod.mk.injEq, and_true, show s.ready.pos + 1 + n = s.ready.pos + (n + 1) by omega]
  apply List.ext_getElem?; intro j
  cases j with
  | zero => simp [getElem?_window]; rw [List.getElem?_eq_getElem (by omega)]; rfl
  | succ j => simp [getElem?_window, show s.ready.pos + 1 + j = s.ready.pos + (j + 1) by omega]

/-! ## Words -/

theorem window_mixAt_apart (s t : Bytes) (i o n : Nat) (h : i + t.length ≤ o) : window (mixAt s i t) o n = window s o n := by
  apply List.ext_getElem?; intro j
  simp only [getElem?_window, getElem?_mixAt]
  split
  · cases s[o + j]? with
    | none => rfl
    | some x => simp [show i ≤ o + j by omega, List.getElem?_eq_none (show t.length ≤ o + j - i by omega)]
  · rfl

theorem window_splice_apart {α : Type} (s u : List α) (i o n : Nat) (h : i + u.length ≤ o) (hi : i ≤ s.length) :
    window (splice s i u) o n = window s o n := by
  apply List.ext_getElem?; intro j
  simp only [getElem?_window, getElem?_splice _ _ _ _ hi]
  split
  · simp [show ¬ o + j < i by omega, show ¬ o + j < i + u.length by omega]
  · rfl

theorem enc_append (a b x : Nat) : enc a x ++ enc b (x / 256 ^ a) = enc (a + b) x := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_append, length_enc, getElem?_enc]
  by_cases h : j < a
  · simp [h, show j < a + b by omega]
  · simp only [h, ite_false]
    by_cases h2 : j - a < b
    · simp [h2, show j < a + b by omega, byte_div, show j - a + a = j by omega]
    · simp [h2, show ¬ j < a + b by omega]

/-- The two xors of the loop of absorb, eight bytes at a time, at a position `p` with `p + 8 ≤ 136`: the low part
of the shifted word into word `p / 8`, the high part into the next. -/
theorem absorb_words (s w : Bytes) (p : Nat) (hw : w.length = 8) (hs : s.length = 200) (h : p + 8 ≤ 136) :
    let j := p / 8
    let k := p % 8
    let s1 := splice s (8 * j) (enc 8 (le (window s (8 * j) 8) ^^^ le w * 2 ^ (8 * k) % 2 ^ 64))
    splice s1 (8 * j + 8) (enc 8 (le (window s1 (8 * j + 8) 8) ^^^ le w / 2 / 2 ^ (63 - 8 * k))) = mixAt s p w := by
  intro j k s1
  have hk : k < 8 := Nat.mod_lt _ (by decide)
  have hat : p = 8 * j + k := (Nat.div_add_mod p 8).symm
  have lw : le w < 2 ^ 64 := by have := le_lt w; rw [hw] at this; exact this
  have e1 : s1 = mixAt s (8 * j) (enc 8 (le w * 2 ^ (8 * k) % 2 ^ 64)) := splice_word _ _ _ (by omega)
  rw [splice_word s1 (8 * j + 8) _ (by rw [e1, length_mixAt]; omega), e1,
    show 8 * j + 8 = 8 * j + (enc 8 (le w * 2 ^ (8 * k) % 2 ^ 64)).length by simp, ← mixAt_append]
  have pow : (2 : Nat) ^ (8 * k) = 256 ^ k := by rw [Nat.pow_mul]
  have q : le w / 2 / 2 ^ (63 - 8 * k) = le w * 2 ^ (8 * k) / 2 ^ 64 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', Nat.succ_eq_add_one, show 63 - 8 * k + 1 = 64 - 8 * k by omega,
      show (2 : Nat) ^ 64 = 2 ^ (8 * k) * 2 ^ (64 - 8 * k) by rw [← Nat.pow_add]; congr 1; omega,
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (by simp))]
  have big : le w * 2 ^ (8 * k) < 2 ^ 64 * 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lw (Nat.pos_of_ne_zero (by simp)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have e2 : enc 8 (le w * 2 ^ (8 * k) % 2 ^ 64) ++ enc 8 (le w / 2 / 2 ^ (63 - 8 * k)) = zeros k ++ w ++ zeros (8 - k) := by
    apply le_inj (by simp [hw]; omega)
    have z : le (zeros (8 - k)) = 0 := by rw [le, zeros, List.reverse_replicate]; exact beNat_zeros _
    rw [le_append, le_enc, le_enc, length_enc, List.append_assoc, le_zeros, le_append, hw, z, Nat.mul_zero, Nat.add_zero, q,
      show (256 : Nat) ^ 8 = 2 ^ 64 from rfl, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul big), ← pow]
    exact Nat.mod_add_div _ _
  rw [e2, List.append_assoc, mixAt_zeros_left, mixAt_zeros_right, ← hat]

/-- One byte shifted into its place in a word. -/
theorem enc_byte (b k : Nat) (hb : b < 256) (hk : k < 8) :
    enc 8 (b * 2 ^ (8 * k) % 2 ^ 64) = zeros k ++ [UInt8.ofNat b] ++ zeros (7 - k) := by
  apply le_inj (by simp; omega)
  have z : le (zeros (7 - k)) = 0 := by rw [le, zeros, List.reverse_replicate]; exact beNat_zeros _
  rw [le_enc, List.append_assoc, le_zeros, le_append, z, Nat.mul_zero, Nat.add_zero, show (256 : Nat) ^ 8 = 2 ^ 64 from rfl,
    Nat.mod_mod, show le [UInt8.ofNat b] = b by simp [le, beNat, UInt8.toNat_ofNat']; omega, show (2 : Nat) ^ (8 * k) = 256 ^ k by rw [Nat.pow_mul]]
  apply Nat.mod_eq_of_lt
  calc b * 256 ^ k < 256 * 256 ^ k := Nat.mul_lt_mul_of_pos_right hb (Nat.pos_of_ne_zero (by simp))
    _ = 256 ^ (k + 1) := (Nat.pow_succ' ..).symm
    _ ≤ 2 ^ 64 := by rw [show (2 : Nat) ^ 64 = 256 ^ 8 from rfl]; exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The xor of one byte into its word, as the slow path of absorb and finish do it. -/
theorem splice_byte (s : Bytes) (j k b : Nat) (hb : b < 256) (hk : k < 8) (hs : 8 * j + 8 ≤ s.length) :
    splice s (8 * j) (enc 8 (le (window s (8 * j) 8) ^^^ b * 2 ^ (8 * k) % 2 ^ 64)) = xorAt s (8 * j + k) (UInt8.ofNat b) := by
  rw [splice_word _ _ _ hs, enc_byte _ _ hb hk, List.append_assoc, mixAt_zeros_left, mixAt_zeros_right, xorAt_eq]

/-- A word as its bytes, as the fast path of squeeze reads them. -/
theorem enc_window (s : Bytes) (o : Nat) (hs : o + 8 ≤ s.length) : enc 8 (le (window s o 8)) = window s o 8 := by
  have h := enc_le (window s o 8)
  have : (window s o 8).length = 8 := by simp [window]; omega
  rwa [this] at h

/-- A byte of a word, as the slow path of squeeze reads it. -/
theorem byte_window (s : Bytes) (j k : Nat) (hk : k < 8) :
    UInt8.ofNat (le (window s (8 * j) 8) / 2 ^ (8 * k)) = s.getD (8 * j + k) 0 := by
  rw [← window_bytes s (8 * j) k hk, byte, Nat.shiftRight_eq_div_pow]

/-- Word `i` of the state, as the permutation loads it. -/
theorem lane_window (s : Bytes) (i : Nat) (hi : i < 25) : (NistP.Hash.Keccak.lanes s).getD i 0 = UInt64.ofNat (le (window s (8 * i) 8)) := by
  have key : ∀ (c i : Nat) (s : Bytes), i < c →
      ((NistP.Hash.pieces 8 c s).map fun w => UInt64.ofNat (beNat w.reverse)).getD i 0 = UInt64.ofNat (le (window s (8 * i) 8)) := by
    intro c
    induction c with
    | zero => intro _ _ h; omega
    | succ c ih =>
      intro i s h
      cases i with
      | zero => simp [NistP.Hash.pieces, le, window]
      | succ i =>
        simp only [NistP.Hash.pieces, List.map_cons, List.getD_cons_succ]
        rw [ih i _ (by omega)]
        simp only [window, List.drop_drop]; congr 4; omega
  exact key 25 i s hi

end NistP.Edge.Sponge
