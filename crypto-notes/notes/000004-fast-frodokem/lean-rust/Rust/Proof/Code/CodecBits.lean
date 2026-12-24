import Rust.Proof.Steps

/-! Windows of slices, and the bit patterns of frodo::codec. -/

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

/-- An equation of 64-bit words, bit by bit. -/
macro "bits64" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_not]
  interval_cases i <;> simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, BitVec.reduceGetLsb, decide_true,
    decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
    Bool.or_false, Bool.false_or] <;> simp))

theorem mask_toNat (x : u64) (k : Nat) (hk : k ≤ 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have : 2 ^ k - 1 < 2 ^ 64 := by have := Nat.pow_le_pow_right (show 0 < 2 by omega) hk; omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, Nat.and_two_pow_sub_one_eq_mod]

theorem mask15 (x : u64) : (x &&& 0x7fff#64).toNat = x.toNat % 32768 := mask_toNat x 15 (by omega)
theorem mask60 (x : u64) : (x &&& 0xfffffffffffffff#64).toNat = x.toNat % 1152921504606846976 :=
  mask_toNat x 60 (by omega)
theorem mask16 (x : u64) : (x &&& 0xffff#64).toNat = x.toNat % 65536 := mask_toNat x 16 (by omega)
theorem mask8 (x : u64) : (x &&& 0xff#64).toNat = x.toNat % 256 := mask_toNat x 8 (by omega)

theorem lt60 {x : u64} (h : x &&& 0xfffffffffffffff#64 = x) : x.toNat < 1152921504606846976 := by
  rw [← h, mask60]; omega
theorem of_lt60 {x : u64} (h : x.toNat < 1152921504606846976) : x = x &&& 0xfffffffffffffff#64 := by
  apply BitVec.eq_of_toNat_eq; rw [mask60]; omega

theorem swap16 (q : u64) :
    (((q &&& 0xff#64) <<< 8) ||| ((q &&& 0xffff#64) >>> 8)).toNat =
      256 * ((q &&& 0xffff#64).toNat % 256) + (q &&& 0xffff#64).toNat / 256 := by
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ (by bits64)]
  have h8 := mask8 q; have h16 := mask16 q
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, h8, h16]
  have a : q.toNat % 256 * 2 ^ 8 % 2 ^ 64 = q.toNat % 256 * 256 := Nat.mod_eq_of_lt (by omega)
  rw [a, Nat.mod_eq_of_lt (by omega)]
  omega

variable [Unspecified]

theorem four_cases {P : Int → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ l : Int, 0 ≤ l ∧ l < 4 → P l := fun l h => by
  obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  all_goals assumption

theorem quarter0 (x : u64) : quarter x 0 = x >>> 0 &&& 0xffff#64 := by simp [quarter, asU]
theorem quarter1 (x : u64) : quarter x 1 = x >>> 16 &&& 0xffff#64 := by simp [quarter, asU]
theorem quarter2 (x : u64) : quarter x 2 = x >>> 32 &&& 0xffff#64 := by simp [quarter, asU]
theorem quarter3 (x : u64) : quarter x 3 = x >>> 48 &&& 0xffff#64 := by simp [quarter, asU]
theorem part0 (x : u64) : part15 x 0 = x >>> 45 &&& 0x7fff#64 := by simp [part15, asU]
theorem part1 (x : u64) : part15 x 1 = x >>> 30 &&& 0x7fff#64 := by simp [part15, asU]
theorem part2 (x : u64) : part15 x 2 = x >>> 15 &&& 0x7fff#64 := by simp [part15, asU]
theorem part3 (x : u64) : part15 x 3 = x >>> 0 &&& 0x7fff#64 := by simp [part15, asU]

theorem join15_bits (x t r : u64)
    (ht : t = ((x &&& 0x7fff00007fff#64) <<< 15) ||| ((x >>> 16) &&& 0x7fff00007fff#64))
    (hr : r = ((t &&& 0x3fffffff#64) <<< 30) ||| (t >>> 32)) :
    r.toNat < 1152921504606846976 ∧
    ∀ l : Int, 0 ≤ l ∧ l < 4 → (part15 r l).toNat = (quarter x l).toNat % 32768 := by
  have top : r &&& 0xfffffffffffffff#64 = r := by rw [hr, ht]; bits64
  have parts : ∀ l : Int, 0 ≤ l ∧ l < 4 → part15 r l = quarter x l &&& 0x7fff#64 := by
    refine four_cases ?_ ?_ ?_ ?_
    · rw [part0, quarter0, hr, ht]; bits64
    · rw [part1, quarter1, hr, ht]; bits64
    · rw [part2, quarter2, hr, ht]; bits64
    · rw [part3, quarter3, hr, ht]; bits64
  exact ⟨lt60 top, fun l h => by rw [parts l h, mask15]⟩

theorem split15_bits (r t x : u64) (h : r.toNat < 1152921504606846976)
    (ht : t = (r >>> 30) ||| ((r &&& 0x3fffffff#64) <<< 32))
    (hx : x = ((t >>> 15) &&& 0x7fff00007fff#64) ||| ((t &&& 0x7fff00007fff#64) <<< 16)) :
    ∀ l : Int, 0 ≤ l ∧ l < 4 → quarter x l = part15 r l := by
  subst ht hx
  rw [of_lt60 h]
  refine four_cases ?_ ?_ ?_ ?_
  · rw [part0, quarter0]; bits64
  · rw [part1, quarter1]; bits64
  · rw [part2, quarter2]; bits64
  · rw [part3, quarter3]; bits64

theorem swap4_bits (x r : u64)
    (hr : r = ((x &&& 0xff00ff00ff00ff#64) <<< 8) ||| ((x >>> 8) &&& 0xff00ff00ff00ff#64)) :
    ∀ l : Int, 0 ≤ l ∧ l < 4 → ((quarter r l).toNat : Int) =
      256 * (((quarter x l).toNat % 256 : Nat) : Int) + (((quarter x l).toNat / 256 : Nat) : Int) := by
  subst hr
  refine four_cases ?_ ?_ ?_ ?_
  · rw [quarter0, quarter0]; have := swap16 (x >>> 0)
    rw [show (((x &&& 0xff00ff00ff00ff#64) <<< 8) ||| ((x >>> 8) &&& 0xff00ff00ff00ff#64)) >>> 0 &&& 0xffff#64 =
      (((x >>> 0) &&& 0xff#64) <<< 8) ||| (((x >>> 0) &&& 0xffff#64) >>> 8) by bits64]; omega
  · rw [quarter1, quarter1]; have := swap16 (x >>> 16)
    rw [show (((x &&& 0xff00ff00ff00ff#64) <<< 8) ||| ((x >>> 8) &&& 0xff00ff00ff00ff#64)) >>> 16 &&& 0xffff#64 =
      (((x >>> 16) &&& 0xff#64) <<< 8) ||| (((x >>> 16) &&& 0xffff#64) >>> 8) by bits64]; omega
  · rw [quarter2, quarter2]; have := swap16 (x >>> 32)
    rw [show (((x &&& 0xff00ff00ff00ff#64) <<< 8) ||| ((x >>> 8) &&& 0xff00ff00ff00ff#64)) >>> 32 &&& 0xffff#64 =
      (((x >>> 32) &&& 0xff#64) <<< 8) ||| (((x >>> 32) &&& 0xffff#64) >>> 8) by bits64]; omega
  · rw [quarter3, quarter3]; have := swap16 (x >>> 48)
    rw [show (((x &&& 0xff00ff00ff00ff#64) <<< 8) ||| ((x >>> 8) &&& 0xff00ff00ff00ff#64)) >>> 48 &&& 0xffff#64 =
      (((x >>> 48) &&& 0xff#64) <<< 8) ||| (((x >>> 48) &&& 0xffff#64) >>> 8) by bits64]; omega

theorem group15_bits (high low front back : u64) (h1 : high.toNat < 1152921504606846976)
    (h2 : low.toNat < 1152921504606846976) (hf : front = (high <<< 4) ||| (low >>> 56))
    (hb : back = (high <<< 60) ||| low) :
    front >>> 4 = high ∧ back &&& 0xfffffffffffffff#64 = low ∧ be64_byte back 0 = be64_byte front 7 := by
  subst hf hb
  rw [of_lt60 h1, of_lt60 h2]
  refine ⟨by bits64, by bits64, ?_⟩
  simp only [be64_byte, if_true, show ¬((7 : Int) = 0) by omega, show ¬((7 : Int) = 1) by omega,
    show ¬((7 : Int) = 2) by omega, show ¬((7 : Int) = 3) by omega, show ¬((7 : Int) = 4) by omega,
    show ¬((7 : Int) = 5) by omega, show ¬((7 : Int) = 6) by omega, if_false]
  congr 3; bits64

/-- An entry of a window that two splits cut out. -/
theorem index_slice_window (l : List U8) (a k : Nat) (h : a + k ≤ l.length) (j : Int) (h0 : 0 ≤ j) (hj : j < k) :
    Seq.index (by8 ((l.drop a).take k)) j = Seq.index (by8 l) (a + j) := by
  rw [by8_take _ (by simp; omega), by8_drop _ (by omega)]
  grind

theorem window_eq (l : List U8) (a k : Nat) (h : a + k ≤ l.length) :
    by8 ((l.drop a).take k) = Seq.subrange (by8 l) a (a + k) := by
  apply Seq.ext
  · have := Seq.len_subrange (by8 l) a (a + k); simp at *; omega
  · intro j h0 hj
    rw [index_slice_window l a k h j h0 (by simp at hj; omega), Seq.index_subrange] <;> simp at * <;> first | omega | (congr 1; omega)

/-- An entry after a window was written back. -/
theorem index_splice (l y : List U8) (a k : Nat) (hk : y.length = k) (h : a + k ≤ l.length) (j : Int)
    (h0 : 0 ≤ j) (hj : j < l.length) :
    Seq.index (by8 (l.take a ++ (y ++ (l.drop a).drop k))) j =
      if a ≤ j ∧ j < a + k then Seq.index (by8 y) (j - a) else Seq.index (by8 l) j := by
  rw [by8_append, by8_append, by8_take _ (by omega), by8_drop _ (by simp; omega), by8_drop _ (by omega)]
  grind

/-- What two nested mutable splits give back. -/
theorem splice {to_ s y s1 y2 : Aeneas.Std.Slice U8} {a k : Nat}
    {back back1 : Aeneas.Std.Slice U8 × Aeneas.Std.Slice U8 → Aeneas.Std.Slice U8}
    (hs : s.val = to_.val.take a) (hy : y.val = to_.val.drop a) (hs1 : s1.val = y.val.drop k)
    (hb : ∀ s0' s1' : Aeneas.Std.Slice U8, s0'.length = a → s1'.length = to_.length - a →
      (back (s0', s1')).val = s0'.val ++ s1'.val ∧ (back (s0', s1')).length = to_.length)
    (hb1 : ∀ s0' s1' : Aeneas.Std.Slice U8, s0'.length = k → s1'.length = y.length - k →
      (back1 (s0', s1')).val = s0'.val ++ s1'.val ∧ (back1 (s0', s1')).length = y.length)
    (h2 : y2.length = k) (h : a + k ≤ to_.length) :
    (back (s, back1 (y2, s1))).length = to_.length ∧
    (∀ j : Int, 0 ≤ j → j < k → Seq.index (by8 (back (s, back1 (y2, s1))).val) (a + j) = Seq.index (by8 y2.val) j) ∧
    (∀ j : Int, 0 ≤ j → j < a → Seq.index (by8 (back (s, back1 (y2, s1))).val) j = Seq.index (by8 to_.val) j) := by
  simp only [Aeneas.Std.Slice.length] at *
  obtain ⟨e1, l1⟩ := hb1 y2 s1 h2 (by simp [hs1])
  obtain ⟨e, l⟩ := hb s (back1 (y2, s1)) (by simp [hs]; omega) (by simp [l1, hy])
  refine ⟨l, fun j h0 hj => ?_, fun j h0 hj => ?_⟩ <;> rw [e, e1, hs, hs1, hy, index_splice _ _ _ _ h2 h _ (by omega) (by omega)]
  · rw [if_pos (by omega)]; congr 1; omega
  · rw [if_neg (by omega)]

/-- What two nested shared splits cut out. -/
theorem window {from_ x x1 : Aeneas.Std.Slice U8} {a k : Nat}
    (hx : x.val = from_.val.drop a) (hx1 : x1.val = x.val.take k) (h : a + k ≤ from_.length) :
    ∀ j : Int, 0 ≤ j → j < k → Seq.index (by8 x1.val) j = Seq.index (by8 from_.val) (a + j) := by
  intro j h0 hj; rw [hx1, hx, index_slice_window _ _ _ h j h0 hj]

theorem be64_shift {x y : Seq u8} {a b k : Int} (h : ∀ j : Int, 0 ≤ j → j < k → Seq.index x j = Seq.index y (a + j))
    (h0 : 0 ≤ b) (hb : b + 8 ≤ k) : be64_at x b = be64_at y (a + b) := by
  simp only [be64_at, Int.add_assoc]
  rw [h b, h (b + 1), h (b + 2), h (b + 3), h (b + 4), h (b + 5), h (b + 6), h (b + 7)] <;> omega

theorem le64_shift {x y : Seq u8} {a b k : Int} (h : ∀ j : Int, 0 ≤ j → j < k → Seq.index x j = Seq.index y (a + j))
    (h0 : 0 ≤ b) (hb : b + 8 ≤ k) : le64_at x b = le64_at y (a + b) := by
  simp only [le64_at, Int.add_assoc]
  rw [h b, h (b + 1), h (b + 2), h (b + 3), h (b + 4), h (b + 5), h (b + 6), h (b + 7)] <;> omega

theorem word_shift {x y : Seq u8} {a k : Int} (h : ∀ j : Int, 0 ≤ j → j < k → Seq.index x j = Seq.index y (2 * a + j))
    (e : Int) (h0 : 0 ≤ e) (he : 2 * e + 2 ≤ k) : word x e = word y (a + e) := by
  simp only [word]
  rw [h (2 * e), h (2 * e + 1), show 2 * (a + e) = 2 * a + 2 * e by omega, Int.add_assoc] <;> omega

end FrodoAsm.Verus.Kem
