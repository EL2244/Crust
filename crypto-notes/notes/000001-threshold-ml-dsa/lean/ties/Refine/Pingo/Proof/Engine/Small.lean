import Refine.Pingo.Proof.Engine.Product
/-! # Bytes, wires and strings of bits -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine

/-- Words as a string of bits. -/
def bitAt (w : List U64) (i : ℕ) : Bool := (w[i / 64]!).val.testBit (i % 64)
theorem bitAt_or (l : List U64) (p : ℕ) (v : U64) (t : ℕ) (h : p < l.length) (hv : v.val = wd l p ||| t) (j : ℕ) :
    bitAt (l.set p v) j = (bitAt l j || decide (j / 64 = p) && t.testBit (j % 64)) := by
  show (wd _ _).testBit _ = ((wd _ _).testBit _ || _)
  rw [wd_set _ _ _ _ h, hv]
  split_ifs with c
  · rw [c, Nat.testBit_or]; simp
  · simp [c]
theorem put_bits_spec (out : Slice U64) (s : Usize) (w : Slice U64) (m : Usize) (hw : (m.val + 63) / 64 ≤ w.length)
    (ho : s.val + m.val ≤ 64 * out.length) (hl : out.length < 2 ^ 32) (hz : ∀ i, s.val ≤ i → bitAt out.val i = false) :
    small.put_bits out s w m ⦃ r => r.length = out.length ∧ ∀ i, bitAt r.val i =
      if i < s.val then bitAt out.val i else if i < s.val + m.val then bitAt w.val (i - s.val) else false ⦄ := by
  have big := @usize_big
  unfold small.put_bits
  step as ⟨f, hf⟩
  step as ⟨g, hg⟩
  step as ⟨n, hn⟩
  unfold small.put_bits_loop
  refine index_loop _ (fun k (r : Slice U64) => r.length = out.length ∧ ∀ j, bitAt r.val j =
    if j < s.val then bitAt out.val j else if j < s.val + min (64 * k) m.val then bitAt w.val (j - s.val) else false) _ _ _ _ (by simp)
    ⟨rfl, fun j => by
      split_ifs with c d
      exacts [rfl, by simp at d; omega, hz j (by omega)]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : 64 * i.val < m.val := by omega
    simp only [small.put_bits_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i1, e1⟩
    step as ⟨left, e2⟩
    have word : (if left < 64#usize then (do
        let i2 ← Slice.index_usize w i
        let i3 ← 1#u64 <<< left
        let i4 ← i3 - 1#u64
        ok (i2 &&& i4)) else Slice.index_usize w i : Result U64) ⦃ x => ∀ t, x.val.testBit t =
          (decide (t < 64 ∧ 64 * i.val + t < m.val) && bitAt w.val (64 * i.val + t)) ⦄ := by
      have at' (t : ℕ) (ht : t < 64) : bitAt w.val (64 * i.val + t) = (wd w.val i.val).testBit t := by
        rw [bitAt, show (64 * i.val + t) / 64 = i.val by omega, show (64 * i.val + t) % 64 = t by omega]; rfl
      have top (x : U64) (t : ℕ) (ht : ¬ t < 64) : x.val.testBit t = false :=
        Nat.testBit_lt_two_pow (x.hBounds.trans_le (Nat.pow_le_pow_right (by norm_num) (by simpa using ht)))
      split_ifs with c
      · have c : left.val < 64 := by simpa using c
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        have vb : b.val = 2 ^ left.val := by
          rw [hb, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using Nat.pow_lt_pow_right (by norm_num) c)
        have := Nat.two_pow_pos left.val
        step as ⟨d, hd⟩
        intro t
        rw [UScalar.val_and, Nat.testBit_and, hd, vb, Nat.testBit_two_pow_sub_one, ha, wd_get]
        by_cases q : t < 64
        · rw [at' t q, Bool.and_comm]; congr 1; simp only [decide_eq_decide]; omega
        · simp [q]; omega
      · have c : ¬ left.val < 64 := by simpa using c
        step as ⟨a, ha⟩
        rename_i t
        by_cases q : t < 64
        · rw [at' t q, ha, wd_get, decide_eq_true (by omega), Bool.true_and]
        · rw [top a t q]; simp [q]
    step with word as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨p, hp⟩
    step as ⟨o, ho'⟩
    step as ⟨o', back, _, hback⟩
    have b1 (j : ℕ) : bitAt (back (o ||| y)).val j = (bitAt r.val j || decide (j / 64 = p.val) && (decide (g.val ≤ j % 64) && x.val.testBit (j % 64 - g.val))) := by
      rw [hback, Slice.set_val_eq, bitAt_or _ _ _ y.val (by have : r.val.length = out.length := h1; omega) (by rw [UScalar.val_or, ho', wd_get]), hy]
      simp only [U64.size, U64.numBits, UScalarTy.numBits, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, decide_eq_true (by omega : j % 64 < 64), Bool.true_and]
    have l1 : (back (o ||| y)).length = out.length := by rw [hback]; simpa using h1
    have close (r' : Slice U64) (hr : ∀ j, bitAt r'.val j = (bitAt r.val j || decide (s.val + 64 * i.val ≤ j) && x.val.testBit (j - s.val - 64 * i.val))) (j : ℕ) :
        bitAt r'.val j = if j < s.val then bitAt out.val j else if j < s.val + min (64 * (i.val + 1)) m.val then bitAt w.val (j - s.val) else false := by
      rw [hr, h2, hx]
      by_cases c : s.val + 64 * i.val ≤ j
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 64 * i.val + (j - s.val - 64 * i.val) = j - s.val by omega]
        split_ifs with d
        · rw [decide_eq_true c, decide_eq_true (by omega)]; simp
        · rw [decide_eq_false (by omega : ¬ (j - s.val - 64 * i.val < 64 ∧ j - s.val < m.val))]; simp
      · rw [decide_eq_false c]; simp only [Bool.false_and, Bool.or_false]; split_ifs <;> first | rfl | omega
    have low (j : ℕ) (hj : j / 64 ≠ p.val + 1 ∨ g.val = 0 ∨ out.length ≤ p.val + 1) :
        (decide (j / 64 = p.val) && (decide (g.val ≤ j % 64) && x.val.testBit (j % 64 - g.val))) =
        (decide (s.val + 64 * i.val ≤ j) && x.val.testBit (j - s.val - 64 * i.val)) := by
      by_cases c : j / 64 = p.val ∧ g.val ≤ j % 64
      · rw [decide_eq_true c.1, decide_eq_true c.2, decide_eq_true (by omega), show j - s.val - 64 * i.val = j % 64 - g.val by omega]; simp
      · rw [← Bool.and_assoc, ← Bool.decide_and, decide_eq_false c, hx (j - s.val - 64 * i.val), ← Bool.and_assoc, ← Bool.decide_and,
          decide_eq_false (by omega)]; simp
    split_ifs with c
    · have c : g.val ≠ 0 := by simpa [UScalar.eq_equiv] using c
      step as ⟨p1, q1⟩
      step as ⟨p2, q2⟩
      split_ifs with d
      · have d : p2.val < out.length := by rw [← l1]; simpa using d
        step as ⟨u, hu⟩
        step as ⟨v, hv⟩
        step as ⟨p3, q3⟩
        step as ⟨p4, q4⟩
        step as ⟨a, ha⟩
        step as ⟨z, hz'⟩
        refine ⟨_, rfl, by rw [hz']; simpa using l1, close z fun j => ?_⟩
        rw [hz', Slice.set_val_eq, bitAt_or _ _ _ v.val (by simp only [Slice.length] at *; omega) (by rw [UScalar.val_or, ha, wd_get]), b1, hv, Nat.testBit_shiftRight]
        by_cases k : j / 64 = p.val + 1
        · rw [decide_eq_false (by omega : ¬ j / 64 = p.val), decide_eq_true (by omega : j / 64 = p4.val), decide_eq_true (by omega : s.val + 64 * i.val ≤ j),
            show j - s.val - 64 * i.val = u.val + j % 64 by omega]; simp
        · rw [low j (.inl k), decide_eq_false (by omega : ¬ j / 64 = p4.val)]; simp
      · have d : out.length ≤ p2.val := by rw [← l1]; simpa using d
        exact (spec_ok _).2 ⟨_, rfl, l1, close _ fun j => by rw [b1, low j (.inr (.inr (by omega)))]⟩
    · have c : g.val = 0 := by simpa [UScalar.eq_equiv] using c
      exact (spec_ok _).2 ⟨_, rfl, l1, close _ fun j => by rw [b1, low j (.inr (.inl c))]⟩
  · rintro it it' r e ⟨h1, h2⟩
    simp only [small.put_bits_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun j => by rw [h2, min_eq_right (by omega)]⟩
theorem take_bits_spec (b : Slice U8) (s m : Usize) (h : s.val + m.val ≤ 8 * b.length) (hl : s.val + m.val < 2 ^ 32) :
    small.take_bits b s m ⦃ r => IsBits ((m.val + 63) / 64) m.val r.val fun k => ((number (bytes b.val)).testBit (s.val + k)).toNat ⦄ := by
  have big := @usize_big
  unfold small.take_bits
  step as ⟨n, hn⟩
  step as ⟨o, ho⟩
  unfold small.take_bits_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = (m.val + 63) / 64 ∧ ∀ j, bitAt r.val j =
    (decide (j < k) && (number (bytes b.val)).testBit (s.val + j))) _ _ _ _ (by simp)
    ⟨by simp [ho, hn], fun j => by show (wd _ _).testBit _ = _; simp [ho, wd_replicate]⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    simp only [small.take_bits_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨x, hx⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨y, hy⟩
    step as ⟨i5, e5⟩
    step as ⟨z, hz⟩
    step as ⟨i6, e6⟩
    step as ⟨u, back, hu, hback⟩
    refine ⟨_, rfl, by simp [hback, h1], fun j => ?_⟩
    have one : (UScalar.cast .U64 (y &&& 1#u8)).val = ((number (bytes b.val)).testBit (s.val + k.val)).toNat := by
      have lb : (bytes b.val).length = b.length := by simp
      have d := number_digit (bytes b.val) i2.val (by omega)
      have t : (number (bytes b.val)).testBit (s.val + k.val) = x.val.testBit i4.val := by
        rw [show x.val = number (bytes b.val) / 256 ^ i2.val % 256 by rw [d, hx]; simp [bytes], pow256, show 256 = 2 ^ 8 from rfl,
          Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (by omega), Bool.true_and]
        congr 1; omega
      rw [UScalar.cast_val_eq, UScalar.val_and, hy, t, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
      simp only [UScalarTy.numBits, show (1#u8).val = 1 from rfl, Nat.and_one_is_mod]; omega
    simp only [hback, alloc.vec.Vec.set_val_eq]
    rw [bitAt_or _ _ _ z.val (by omega) (by rw [UScalar.val_or, hu, wd_get]), h2, hz, one]
    simp only [U64.size, U64.numBits, UScalarTy.numBits, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, decide_eq_true (by omega : j % 64 < 64), Bool.true_and]
    by_cases c : j = k.val
    · rw [decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_true (by omega), show j % 64 - i5.val = 0 by omega, c]
      cases (number (bytes b.val)).testBit (s.val + k.val) <;> simp
    · have : (decide (j / 64 = i6.val) && (decide (j % 64 ≥ i5.val) && ((number (bytes b.val)).testBit (s.val + k.val)).toNat.testBit (j % 64 - i5.val))) = false := by
        cases (number (bytes b.val)).testBit (s.val + k.val)
        · simp
        · by_cases q : j / 64 = i6.val ∧ j % 64 ≥ i5.val
          · obtain ⟨t, ht⟩ : ∃ t, j % 64 - i5.val = t + 1 := ⟨j % 64 - i5.val - 1, by omega⟩
            simp [ht, Nat.testBit_succ]
          · rw [← Bool.and_assoc, ← Bool.decide_and, decide_eq_false q, Bool.false_and]
      rw [this, Bool.or_false]; congr 1; simp only [decide_eq_decide]; omega
  · rintro it it' r e ⟨h1, h2⟩
    simp only [small.take_bits_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun j hj => by have := h2 j; rw [decide_eq_true hj, Bool.true_and, bitAt] at this; rw [this]⟩

end Refine.Pingo.Eng
