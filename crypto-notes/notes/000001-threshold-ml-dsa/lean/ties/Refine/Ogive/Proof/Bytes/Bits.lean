import Refine.Ogive.Proof.Bytes.Wipe
/-! # Strings of bits -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)

theorem bits_sum (p : ℕ → Bool) (w : ℕ) : (∑ e ∈ Finset.range w, if p e then 2 ^ e else 0) < 2 ^ w ∧
    ∀ k, (∑ e ∈ Finset.range w, if p e then 2 ^ e else 0).testBit k = (decide (k < w) && p k) := by
  induction w with
  | zero => simp
  | succ w ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.sum_range_succ]
    refine ⟨by split <;> omega, fun k => ?_⟩
    by_cases hp : p w
    · rw [if_pos hp, Nat.add_comm, show 2 ^ w = 2 ^ w * 1 by simp, Nat.testBit_two_pow_mul_add _ (by simpa using h1), h2]
      rcases Nat.lt_trichotomy k w with h | rfl | h
      · simp [h, Nat.lt_succ_of_lt h]
      · simp [hp]
      · have : Nat.testBit 1 (k - w) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
        simp [show ¬ k < w by omega, show ¬ k < w + 1 by omega, this]
    · rw [if_neg hp, Nat.add_zero, h2]
      rcases Nat.lt_trichotomy k w with h | rfl | h
      · simp [h, Nat.lt_succ_of_lt h]
      · simp [hp]
      · simp [show ¬ k < w by omega, show ¬ k < w + 1 by omega]
theorem field_lt (b : Bytes) (a w : ℕ) : field b a w < 2 ^ w := by
  exact (bits_sum (fun e => bitAt b (a + e)) w).1
theorem field_testBit (b : Bytes) (a w e : ℕ) : (field b a w).testBit e = (decide (e < w) && bitAt b (a + e)) := by
  exact (bits_sum (fun e => bitAt b (a + e)) w).2 e
theorem number_testBit (x : Bytes) (e : ℕ) : (number x).testBit e = bitAt x e := by
  induction x generalizing e with
  | nil => simp [number, bitAt]
  | cons a x ih =>
    rw [number_cons, Nat.add_comm, show 256 * number x = 2 ^ 8 * number x by norm_num, Nat.testBit_two_pow_mul_add (i := 8) _ a.isLt]
    split
    · rename_i h
      simp [bitAt, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · rename_i h
      obtain ⟨k, rfl⟩ : ∃ k, e = k + 8 := ⟨e - 8, by omega⟩
      rw [Nat.add_sub_cancel, ih, bitAt, bitAt, Nat.add_div_right _ (by decide), Nat.add_mod_right]; rfl
theorem bitAt_high (b : Bytes) {e : ℕ} (h : 8 * b.length ≤ e) : bitAt b e = false := by
  rw [bitAt, List.getD_eq_default _ _ (by omega)]; simp
theorem bitAt_part (b : Bytes) (a n e : ℕ) : bitAt (part b a n) e = (decide (e < 8 * n) && bitAt b (8 * a + e)) := by
  by_cases h : e < 8 * n
  · have : e / 8 < n := by omega
    simp only [bitAt, part, h, decide_true, Bool.true_and, List.getD_eq_getElem?_getD, List.getElem?_take, this, if_true,
      List.getElem?_drop, show (8 * a + e) / 8 = a + e / 8 by omega, show (8 * a + e) % 8 = e % 8 by omega]
  · rw [bitAt_high _ (by have : (part b a n).length ≤ n := by simp [part]
                         omega)]; simp [h]
theorem bitAt_bytes (l : List U8) (e : ℕ) : bitAt (bytes l) e = (l[e / 8]!).val.testBit (e % 8) := by
  rw [bitAt, List.getD_eq_getElem?_getD, bytes, List.getElem?_map, List.getElem!_eq_getElem?_getD]
  cases l[e / 8]? <;> rfl
/-- Whole bytes read as bits are the integer of these bytes. -/
theorem field_bytes (b : Bytes) (a n : ℕ) : field b (8 * a) (8 * n) = num b a n := by
  refine Nat.eq_of_testBit_eq fun e => ?_
  rw [field_testBit, num, number_testBit, bitAt_part]
@[simp] theorem lowBits_length (w x : ℕ) : (lowBits w x).length = w := by simp [lowBits]
@[simp] theorem bitString_length (l : List Bool) : (bitString l).length = (l.length + 7) / 8 := by simp [bitString]
theorem bitAt_bitString (l : List Bool) (e : ℕ) : bitAt (bitString l) e = l.getD e false := by
  by_cases h : e / 8 < (l.length + 7) / 8
  · have k := bits_sum (fun i => l.getD (8 * (e / 8) + i) false) 8
    rw [bitAt, bitString, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
    simp only [Option.map_some, Option.getD_some, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (b := 256) k.1, k.2, Nat.div_add_mod]
    simp [Nat.mod_lt]
  · rw [bitAt_high _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
/-- Strings of one length with the same bits are equal. -/
theorem bits_ext {a b : Bytes} (hl : a.length = b.length) (h : ∀ e, bitAt a e = bitAt b e) : a = b := by
  refine List.ext_getElem hl fun i h1 h2 => Fin.ext (Nat.eq_of_testBit_eq fun e => ?_)
  by_cases he : e < 8
  · have := h (8 * i + e)
    rwa [bitAt, bitAt, show (8 * i + e) / 8 = i by omega, show (8 * i + e) % 8 = e by omega, List.getD_eq_getElem _ _ h1,
      List.getD_eq_getElem _ _ h2] at this
  · have p : 256 ≤ 2 ^ e := Nat.pow_le_pow_right (n := 2) (by decide) (i := 8) (by omega)
    rw [Nat.testBit_lt_two_pow (a[i].isLt.trans_le p), Nat.testBit_lt_two_pow (b[i].isLt.trans_le p)]
theorem pack_length (w : ℕ) (v : List ℕ) : (pack w v).length = (w * v.length + 7) / 8 := by
  have : (v.flatMap (lowBits w)).length = w * v.length := by
    induction v with
    | nil => simp
    | cons a v ih => simp only [List.flatMap_cons, List.length_append, ih, lowBits_length, List.length_cons]; ring
  rw [pack, bitString_length, this]

@[step] theorem bits_at_spec (b : Slice U8) (a w : Usize) (hw : w.val ≤ 64) (h : a.val + w.val ≤ 8 * b.length)
    (hm : a.val + w.val ≤ Usize.max) : pack.bits_at b a w ⦃ r => r.val = field (bytes b.val) a.val w.val ⦄ := by
  unfold pack.bits_at pack.bits_at_loop
  simp only [Slice.length] at h
  refine loop.spec_decr_nat (fun x => w.val - x.1.val)
    (fun x => x.1.val ≤ w.val ∧ ∀ e, x.2.val.testBit e = (decide (e < x.1.val) && bitAt (bytes b.val) (a.val + e))) _ _ _ ?_
    ⟨by simp, by simp⟩
  rintro ⟨d, x⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold pack.bits_at_loop.body
  dsimp only
  split
  · rename_i hd
    have hd : d.val < w.val := by scalar_tac
    simp only [lift, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨u, hu⟩
    step as ⟨l, hl⟩
    step as ⟨m, hm'⟩
    step as ⟨s, hs⟩
    replace hs : s.val = min l.val m.val := by rw [hs]; simp
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    refine spec_bind (Rime.Tie.slice_index b i4 (by omega)) fun y hy => ?_
    step as ⟨z, hz⟩
    step as ⟨o, ho⟩
    have s8 : s.val ≤ 8 := by omega
    have p8 : 2 ^ s.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) s8
    have p0 : 0 < 2 ^ s.val := Nat.two_pow_pos _
    replace ho : o.val = 2 ^ s.val := by rw [ho, Nat.shiftLeft_eq, U64.size_eq]; simp; omega
    step as ⟨k, hk⟩
    step as ⟨t, ht⟩
    step as ⟨d', hd'⟩
    refine ⟨by omega, fun e => ?_, by omega⟩
    rw [UScalar.val_or, Nat.testBit_or, h2, ht, U64.size_eq, show 18446744073709551616 = 2 ^ 64 by norm_num, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, UScalar.val_and, Nat.testBit_and, hk, ho, Nat.testBit_two_pow_sub_one]
    simp only [core.convert.num.FromU64U8.from_val_eq, hz, Nat.testBit_shiftRight, bitAt_bytes, hy]
    by_cases c1 : e < d.val
    · simp [c1, show e < d'.val by omega, show ¬ e ≥ d.val by omega]
    · by_cases c2 : e < d'.val
      · simp [c1, c2, show e < 64 by omega, show e ≥ d.val by omega, show e - d.val < s.val by omega,
          show (a.val + e) / 8 = i4.val by omega, show (a.val + e) % 8 = u.val + (e - d.val) by omega]
      · simp [c1, c2, show ¬ e - d.val < s.val by omega]
  · rename_i hd
    have hd : d.val = w.val := by scalar_tac
    exact (spec_ok _).2 (Nat.eq_of_testBit_eq fun e => by rw [h2, field_testBit, hd])
@[step] theorem holds_bits_spec (b : Slice U8) (n : Usize) :
    pack.holds_bits b n ⦃ r => r = decide (HoldsBits (bytes b.val) n.val) ⦄ := by
  unfold pack.holds_bits
  step as ⟨c, hc⟩
  replace hc : c.val = (n.val + 7) / 8 := by rw [hc]; rfl
  split
  · rename_i hl
    have hl : b.val.length = (n.val + 7) / 8 := by scalar_tac
    step as ⟨u, hu⟩
    split
    · rename_i h0
      have h0 : n.val % 8 = 0 := by scalar_tac
      exact (spec_ok _).2 (decide_eq_true ⟨by simpa using hl, fun e he => bitAt_high _ (by simp; omega)⟩).symm
    · rename_i h0
      have h0 : n.val % 8 ≠ 0 := by scalar_tac
      step as ⟨k, hk⟩
      refine spec_bind (Rime.Tie.slice_index b k (by omega)) fun y hy => ?_
      step as ⟨v, hv⟩
      step as ⟨z, hz⟩
      rw [decide_eq_decide, UScalar.eq_equiv, hz]
      refine ⟨fun h => ⟨by simpa using hl, fun e he => ?_⟩, fun h => Nat.eq_of_testBit_eq fun e => ?_⟩
      · by_cases c1 : e / 8 = k.val
        · have := congrArg (·.testBit (e % 8 - v.val)) h
          simp only [Nat.testBit_shiftRight, show v.val + (e % 8 - v.val) = e % 8 by omega] at this
          rw [bitAt_bytes, c1, ← hy, this]; simp
        · exact bitAt_high _ (by simp; omega)
      · rw [Nat.testBit_shiftRight, show (0#u8).val = 0 from rfl, Nat.zero_testBit]
        by_cases c1 : v.val + e < 8
        · have := h.2 (8 * k.val + (v.val + e)) (by omega)
          rwa [bitAt_bytes, show (8 * k.val + (v.val + e)) / 8 = k.val by omega, show (8 * k.val + (v.val + e)) % 8 = v.val + e by omega,
            ← hy] at this
        · exact Nat.testBit_lt_two_pow (y.hBounds.trans_le (Nat.pow_le_pow_right (by decide) (by simp [UScalarTy.numBits]; omega)))
  · rename_i hl
    refine (spec_ok _).2 (decide_eq_false fun h => hl ?_).symm
    have := h.1
    rw [bytes_length] at this
    scalar_tac
/-- x has room for n bits, and holds the bits l so far. -/
structure IsBits (x : pack.Bits) (n : ℕ) (l : List Bool) : Prop where
  (room : x.bytes.val.length = (n + 7) / 8) (small : n ≤ Usize.max) (place : x.at.val = l.length)
  (bits : ∀ e, bitAt (bytes x.bytes.val) e = l.getD e false)
@[step] theorem bits_new_spec (n : Usize) : pack.Bits.new n ⦃ x => IsBits x n.val [] ⦄ := by
  unfold pack.Bits.new
  step as ⟨c, hc⟩
  step as ⟨v, hv, hv'⟩
  simp only [wiped_new, bind_tc_ok]
  refine (spec_ok _).2 ⟨by show v.val.length = _; rw [hv, List.length_replicate, hc]; rfl, by scalar_tac, rfl, fun e => ?_⟩
  show bitAt (bytes v.val) e = _
  rw [bitAt_bytes, hv, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp [show (default : U8).val = 0 from rfl]
theorem put_spec {x : pack.Bits} {n : ℕ} {l : List Bool} (h : IsBits x n l) (v : U64) (w : Usize) (hw : w.val ≤ 64)
    (hn : l.length + w.val ≤ n) : pack.Bits.put x v w ⦃ y => IsBits y n (l ++ lowBits w.val v.val) ⦄ := by
  unfold pack.Bits.put pack.Bits.put_loop
  have small := h.small
  refine loop.spec_decr_nat (fun y => y.2.1.val)
    (fun y => ∃ d, d + y.2.1.val = w.val ∧ y.2.2.val = v.val >>> d ∧ IsBits y.1 n (l ++ lowBits d v.val)) _ _ _ ?_
    ⟨0, by simp, by simp, by simpa [lowBits] using h⟩
  rintro ⟨y, left, z⟩ ⟨d, h1, h2, h3⟩
  dsimp only at h1 h2 h3
  unfold pack.Bits.put_loop.body
  dsimp only
  have place : y.at.val = l.length + d := by simpa using h3.place
  have room := h3.room
  split
  · rename_i hd
    have hd : 0 < left.val := by scalar_tac
    simp only [lift, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨m, hm'⟩
    step as ⟨s, hs⟩
    replace hs : s.val = min left.val m.val := by rw [hs]; simp
    step as ⟨o, ho⟩
    have s8 : s.val ≤ 8 := by omega
    have p8 : 2 ^ s.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) s8
    have p0 : 0 < 2 ^ s.val := Nat.two_pow_pos _
    replace ho : o.val = 2 ^ s.val := by rw [ho, Nat.shiftLeft_eq, U64.size_eq]; simp; omega
    step as ⟨k, hk⟩
    step as ⟨t, ht⟩
    step as ⟨i, hi⟩
    step as ⟨c, back, hc, hback⟩
    step as ⟨z', hz'⟩
    step as ⟨p, hp⟩
    step as ⟨left', hleft⟩
    refine ⟨⟨d + s.val, by omega, by rw [hz', h2, Nat.shiftRight_add], ?_, small, by simp; omega, fun e => ?_⟩, by omega⟩
    · show (back _).val.length = _
      simp [hback, room]
    show bitAt (bytes (back _).val) e = _
    have old := h3.bits e
    have get (q : ℕ) : (l ++ lowBits q v.val).getD e false =
        if e < l.length then l.getD e false else decide (e - l.length < q) && v.val.testBit (e - l.length) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append]
      split
      · rw [List.getD_eq_getElem?_getD]
      · by_cases c : e - l.length < q <;> simp [lowBits, c]
    rw [get] at old ⊢
    rw [bitAt_bytes] at old ⊢
    rw [hback, alloc.vec.Vec.set_val_eq, Rime.Tie.get_set _ _ _ _ (by omega)]
    by_cases c0 : e / 8 = i.val
    · rw [if_pos c0, UScalar.val_or, Nat.testBit_or, ht, U8.size_eq, show 256 = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft, UScalar.cast_val_eq, Nat.testBit_mod_two_pow, UScalar.val_and, Nat.testBit_and, hk, ho,
        Nat.testBit_two_pow_sub_one, h2, Nat.testBit_shiftRight, hc, ← getElem!_pos y.bytes.val i.val (by omega), ← c0, old]
      have := Nat.mod_lt e (show 0 < 8 by decide)
      by_cases c1 : e < l.length
      · simp [c1, show ¬ e % 8 ≥ u.val by omega]
      · by_cases c2 : e - l.length < d
        · simp [c1, c2, show ¬ e % 8 ≥ u.val by omega, show e - l.length < d + s.val by omega]
        · by_cases c3 : e - l.length < d + s.val
          · simp [c1, c2, c3, this, show e % 8 ≥ u.val by omega, show e % 8 - u.val < s.val by omega, UScalarTy.numBits,
              show e % 8 - u.val < 8 by omega, show d + (e % 8 - u.val) = e - l.length by omega]
          · simp [c1, c2, c3, show ¬ e % 8 - u.val < s.val by omega]
    · rw [if_neg c0, old]
      split
      · rfl
      · congr 1
        exact decide_eq_decide.2 (by omega)
  · rename_i hd
    have hd : d = w.val := by scalar_tac
    exact (spec_ok _).2 (hd ▸ h3)
theorem IsBits.full {x : pack.Bits} {n : ℕ} {l : List Bool} (h : IsBits x n l) (hl : l.length = n) :
    bytes x.bytes.val = bitString l := by
  exact bits_ext (by rw [bytes_length, h.room, bitString_length, hl]) fun e => by rw [h.bits, bitAt_bitString]
end Refine.Ogive
