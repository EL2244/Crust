import Refine.RimeEarned.Proof.Frame
import Refine.Mldsa.Proof.Pack
/-! # Bit strings -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

open Basics ControlFlow
namespace Basics
/-- Bit p of a string of bytes. -/
def bit (b : Bytes) (p : ℕ) : Bool := (b.getD (p / 8) 0).val.testBit (p % 8)
theorem bit_pack (v : List Bool) (p : ℕ) : bit (bitsToBytes v) p = v.getD p false := by
  have a := getD_bits (bytesToBits (bitsToBytes v)) p
  rw [bitsToInteger_bytesToBits, number_bitsToBytes, ← getD_bits, bytesToBits_getD] at a
  revert a; unfold bit
  cases v.getD p false <;> cases Nat.testBit _ _ <;> simp
theorem bit_ext {a b : Bytes} (hl : a.length = b.length) (h : ∀ p < 8 * a.length, bit a p = bit b p) : a = b := by
  refine List.ext_getElem hl fun j h1 h2 => Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases c : i < 8
  · have := h (8 * j + i) (by omega)
    simpa [bit, show (8 * j + i) / 8 = j by omega, Nat.mod_eq_of_lt c, List.getD_eq_getElem?_getD, h1, h2] using this
  · have p : 256 ≤ 2 ^ i := (show 256 = 2 ^ 8 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow (a[j].isLt.trans_le p), Nat.testBit_lt_two_pow (b[j].isLt.trans_le p)]
theorem bit_bytes (l : List U8) (p : ℕ) : bit (bytes l) p = (l[p / 8]!).val.testBit (p % 8) := by
  have : (bytes l).getD (p / 8) 0 = (bytes l)[p / 8]! := by rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
  rw [bit, this, bytes_get, byte_val]
theorem number_bit (b : Bytes) (p : ℕ) : (Pack.number b).testBit p = bit b p := by
  have a := getD_bits (bytesToBits b) p
  rw [bitsToInteger_bytesToBits, bytesToBits_getD] at a
  rw [Nat.testBit_eq_decide_div_mod_eq, ← a, bit]
  cases Nat.testBit _ _ <;> simp
theorem pack_injective {u v : List Bool} (hl : u.length = v.length) (h : bitsToBytes u = bitsToBytes v) : u = v :=
  List.ext_getElem hl fun p h1 h2 => by
    have := bit_pack u p
    rw [h, bit_pack] at this
    simpa [List.getD_eq_getElem?_getD, h1, h2] using this.symm
theorem bool_size (b : Bool) : (core.convert.num.FromUsizeBool.from b).val = b.toNat := by cases b <;> rfl
theorem bool_byte (b : Bool) : (core.convert.num.FromU8Bool.from b).val = b.toNat := by cases b <;> rfl
theorem vec_mut {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i ⦃ r => r.1 = v.val[i.val]! ∧ ∀ u, (r.2 u).val = v.val.set i.val u ⦄ := by
  refine spec_mono (alloc.vec.Vec.index_mut_usize_spec v i h) fun r hr => ⟨by rw [hr.1, getElem!_pos], fun u => by rw [hr.2]; simp⟩
end Basics
@[step] theorem join_spec (a b : Slice U8) (h : a.length + b.length ≤ Usize.max) : pack.join a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  have h : a.val.length + b.val.length ≤ Usize.max := h
  unfold pack.join
  step as ⟨i, hi⟩
  step as ⟨u, hu⟩
  · simp
  step as ⟨v, hv⟩
  · simp [hu]; omega
  simp [hv, hu]
@[step] theorem bits_len_spec (k : Usize) : pack.bits_len k ⦃ r => r.val = bitsLen k.val ⦄ := by
  unfold pack.bits_len
  exact spec_mono (core.num.Usize.div_ceil_spec k 8#usize (by simp)) fun r hr => by rw [hr, bitsLen]; rfl
theorem bitsToBytes_length (v : List Bool) : (bitsToBytes v).length = bitsLen v.length := Fips204.bitsToBytes_length v
@[step] theorem put_bits_spec (out : alloc.vec.Vec U8) (v : Slice Bool) (h : out.length + bitsLen v.length ≤ Usize.max) :
    pack.put_bits out v ⦃ r => bytes r.val = bytes out.val ++ bitsToBytes v.val ⦄ := by
  have h : out.val.length + bitsLen v.val.length ≤ Usize.max := h
  unfold pack.put_bits
  step as ⟨n, hn⟩
  have hn : n.val = bitsLen v.val.length := by simpa using hn
  step as ⟨e, he⟩
  have he : e.val = out.val.length + bitsLen v.val.length := by simpa [hn] using he
  step as ⟨w, hw⟩
  unfold pack.put_bits_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => ∃ tail, s.val = out.val ++ tail ∧ tail.length = bitsLen v.val.length ∧
    ∀ p, (tail[p / 8]!).val.testBit (p % 8) = (decide (p < k) && v.val.getD p false)) _ _ _ _ (by simp)
    ⟨List.replicate (bitsLen v.val.length) 0#u8, by rw [hw, he]; simp [List.resize], by simp, fun p => ?_⟩ ?_ ?_
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> simp
  · rintro j it it' s hj ei ⟨tail, hs, hl, ht⟩
    have hj : j.val < v.val.length := by simpa using hj
    have hj8 : j.val / 8 < tail.length := by rw [hl, bitsLen]; omega
    simp only [pack.put_bits_loop.body, ei, bind_tc_ok, lift]
    refine spec_bind (slice_index v j hj) fun b hb => ?_
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    have h4 : i4.val = out.val.length + j.val / 8 := by simpa [h3] using h4
    refine spec_bind (vec_mut s i4 (by rw [hs, h4]; simp; omega)) fun ⟨x, back⟩ ⟨hx, hback⟩ => (spec_ok _).2 ⟨_, rfl,
      tail.set (j.val / 8) (x ||| i2), ?_, by simpa using hl, fun p => ?_⟩
    · rw [hback, hs, h4, List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left]
    · have hx : x = tail[j.val / 8]! := by
        rw [show x = s.val[i4.val]! from hx, hs, h4, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, ← List.getElem!_eq_getElem?_getD]
      have hb' : v.val.getD j.val false = b := by rw [hb, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
      have lt : j.val % 8 < 8 := Nat.mod_lt _ (by norm_num)
      have h2' : ∀ q, i2.val.testBit q = (decide (q = j.val % 8) && b) := fun q => by
        rw [h2, h1, bool_byte, Nat.mod_eq_of_lt (by
          generalize j.val % 8 = r at lt; cases b <;> interval_cases r <;> simp [U8.size, U8.numBits])]
        cases b
        · simp
        · simp [Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]
      rw [get_set _ _ _ _ hj8]
      split_ifs with c
      · rw [UScalar.val_or, Nat.testBit_or, hx, ← c, ht p, h2']
        by_cases d : p = j.val
        · subst d; rw [hb']; simp
        · have : ¬ p % 8 = j.val % 8 := by omega
          simp only [this, decide_false, Bool.false_and, Bool.or_false]
          congr 1; simp; omega
      · rw [ht p]; congr 1; simp; omega
  · rintro it it' s ei ⟨tail, hs, hl, ht⟩
    simp only [pack.put_bits_loop.body, ei, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hs, bytes_append]
    congr 1
    refine bit_ext (by simp [hl, bitsToBytes_length]) fun p _ => ?_
    rw [bit_bytes, ht, bit_pack]
    by_cases c : p < v.val.length <;> simp [c]
theorem Basics.take_loop (b : Slice U8) (k : Usize) (hk : bitsLen k.val ≤ b.val.length) :
    pack.take_bits_loop0 ⟨0#usize, k⟩ b (alloc.vec.Vec.with_capacity Bool k) ⦃ r => r.val = (List.range k.val).map (bit (bytes b.val)) ⦄ := by
  unfold pack.take_bits_loop0
  refine index_loop _ (fun j (s : alloc.vec.Vec Bool) => s.val = (List.range j).map (bit (bytes b.val))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' s hj ei hs
    have : k.val ≤ Usize.max := by scalar_tac
    simp only [pack.take_bits_loop0.body, ei, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    refine spec_bind (slice_index b i (by rw [bitsLen] at hk; omega)) fun x hx => ?_
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨s', hs'⟩
    · rw [hs]; simp; omega
    refine ⟨_, rfl, ?_⟩
    rw [hs', hs, List.range_succ, List.map_append, List.map_singleton, bit_bytes, ← hi, ← hx, ← h2]
    congr 2
    rw [Bool.eq_iff_iff, decide_eq_true_iff, UScalar.eq_equiv, UScalar.val_and, h3, Nat.testBit, Nat.and_comm]
    show 1 &&& _ = 1 ↔ _
    simp [Nat.one_and_eq_mod_two]
  · intro it it' s ei hs
    simp only [pack.take_bits_loop0.body, ei, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem Basics.takeBits_some {K : ℕ} {b : Bytes} (hl : b.length = bitsLen K) (h : ∀ p, K ≤ p → p < 8 * b.length → bit b p = false) :
    takeBits K b = some ((List.range K).map (bit b)) := by
  have e : bitsToBytes ((List.range K).map (bit b)) = b := by
    refine bit_ext (by simp [bitsToBytes_length, hl]) fun p hp => ?_
    rw [bit_pack]
    by_cases c : p < K
    · simp [List.getD_eq_getElem?_getD, c]
    · rw [h p (by omega) (by simpa [bitsToBytes_length, hl] using hp)]; simp [List.getD_eq_getElem?_getD, c]
  exact decode_some (by simp) e fun u hu e' => pack_injective (by simpa using hu) (e'.trans e.symm)
theorem takeBits_length {K b v} (h : takeBits K b = some v) : v.length = K ∧ b.length = bitsLen K := by
  obtain ⟨h1, h2⟩ := of_decode h
  exact ⟨h1, by rw [← h2, bitsToBytes_length, h1]⟩
@[step] theorem take_bits_spec (b : Slice U8) (k : Usize) :
    pack.take_bits b k ⦃ r => Gives (·.val = ·) r (must .malformed (takeBits k.val (bytes b.val))) ⦄ := by
  unfold pack.take_bits
  step as ⟨n, hn⟩
  split_ifs with c
  · have : b.val.length ≠ bitsLen k.val := by scalar_tac
    rw [takeBits, decode_none fun v hv e => this (by rw [← bytes_length, ← e, bitsToBytes_length, hv])]
    exact (spec_ok _).2 rfl
  have hl : b.val.length = bitsLen k.val := by scalar_tac
  have hl' := hl
  rw [bitsLen] at hl'
  step as ⟨i2, h2⟩
  split_ifs with d
  · have d : k.val % 8 ≠ 0 := by scalar_tac
    step as ⟨i3, h3⟩
    refine spec_bind (slice_index b i3 (by omega)) fun x hx => ?_
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    have key : i6.val = 0 ↔ ∀ p, k.val ≤ p → p < 8 * b.val.length → bit (bytes b.val) p = false := by
      rw [h6, h5, hx, h3]
      refine ⟨fun z p p1 p2 => ?_, fun z => Nat.eq_of_testBit_eq fun i => ?_⟩
      · have := congrArg (·.testBit (p % 8 - k.val % 8)) z
        simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at this
        rwa [bit_bytes, show p / 8 = k.val / 8 by omega, show p % 8 = k.val % 8 + (p % 8 - k.val % 8) by omega]
      · rw [Nat.testBit_shiftRight, Nat.zero_testBit]
        by_cases c : k.val % 8 + i < 8
        · have := z (k.val + i) (by omega) (by omega)
          rwa [bit_bytes, show (k.val + i) / 8 = k.val / 8 by omega, show (k.val + i) % 8 = k.val % 8 + i by omega] at this
        · exact Nat.testBit_lt_two_pow ((byte _).isLt.trans_le
            ((show 256 = 2 ^ 8 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))))
    split_ifs with f
    · have f : i6.val ≠ 0 := by scalar_tac
      rw [takeBits, decode_none fun v hv e => f (key.2 fun p p1 _ => by
        rw [← e, bit_pack]; simp [List.getD_eq_getElem?_getD, show v.length ≤ p by omega])]
      exact (spec_ok _).2 rfl
    · have f : i6.val = 0 := by simpa [UScalar.eq_equiv] using f
      rw [takeBits_some (by simpa using hl) (by simpa using key.1 f)]
      exact spec_bind (take_loop b k hl.ge) fun r hr => (spec_ok _).2 hr
  · have d : k.val % 8 = 0 := by scalar_tac
    rw [takeBits_some (by simpa using hl) fun p p1 p2 => by simp at p2; omega]
    exact spec_bind (take_loop b k hl.ge) fun r hr => (spec_ok _).2 hr
@[step] theorem ones_spec (v : Slice Bool) : pack.ones v ⦃ r => r.val = v.val.count true ⦄ := by
  unfold pack.ones pack.ones_loop
  refine index_loop _ (fun j (s : Usize) => s.val = (v.val.take j).count true) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' s hj ei hs
    have hj : j.val < v.val.length := by simpa using hj
    have h1 : (v.val.take j.val).count true ≤ j.val := List.count_le_length.trans (by simp)
    have h2 : v.val.length ≤ Usize.max := v.property
    simp only [pack.ones_loop.body, ei, bind_tc_ok, lift]
    refine spec_bind (slice_index v j hj) fun b hb => ?_
    have h3 := bool_size b
    have h4 : b.toNat ≤ 1 := Bool.toNat_le b
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', h3, hs, take_succ_get _ _ hj, ← hb, List.count_append]
    cases b <;> rfl
  · intro it it' s ei hs
    simp only [pack.ones_loop.body, ei, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, List.take_of_length_le (by simp)]⟩
end Refine.RimeEarned
