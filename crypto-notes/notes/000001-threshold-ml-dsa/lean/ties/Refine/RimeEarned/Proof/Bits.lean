import Refine.RimeEarned.Proof.Bits.Strings
/-! # Digits, nibbles and packed polynomials -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Basics ControlFlow
theorem Basics.most_range {M : ℕ} (hM : 2 ≤ M ∧ M ≤ 256) : 128 < most M ∧ most M ≤ 256 := by
  have : ∀ M ≤ 256, 2 ≤ M → 128 < most M ∧ most M ≤ 256 := by decide +kernel
  exact this M hM.2 hM.1
theorem room_spec (M : U32) (n : Usize) (hM : 2 ≤ M.val ∧ M.val ≤ 256) (hn : n.val ≤ 2 ^ 20) :
    pack.room M n ⦃ r => r.val = room M.val n.val ∧ r.val ≤ 2 ^ 22 ⦄ := by
  have := @usize_big
  have hm := most_range hM
  have hs : n.val.sqrt ≤ 2 ^ 10 := (Nat.sqrt_le_sqrt hn).trans (by norm_num)
  have hd : 256 * n.val / most M.val ≤ 2 * n.val := Nat.div_le_of_le_mul (by nlinarith)
  unfold pack.room
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  · rw [h1]; exact hm.2.trans (by simp [U32.max, U32.numBits])
  have h2 : i2.val = most M.val := by rw [h2, h1]; rfl
  step as ⟨i3, h3⟩
  have h3 : i3.val = most M.val := by rw [h3, ← h2]; simp
  step as ⟨i4, h4⟩
  simp only [core.num.Usize.isqrt, bind_tc_ok]
  have h5 := usize_mk_val n.val.sqrt (by omega)
  rw [hi, h3] at h4
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  rw [h8, h7, h6, h4, h5, room]
  exact ⟨rfl, by omega⟩
theorem Basics.residue_byte : ∀ M ≤ 256, 2 ≤ M → ∀ y < 256, y * (65536 / M + 1) / 2 ^ 16 * M ≤ y ∧
    y - y * (65536 / M + 1) / 2 ^ 16 * M = y % M := by
  intro M _ h2 y hy
  have e : y * (65536 / M + 1) / 2 ^ 16 = y / M := by
    have a := Nat.div_add_mod 65536 M
    have b := Nat.mod_lt 65536 (show 0 < M by omega)
    have c := Nat.div_add_mod y M
    have d := Nat.mod_lt y (show 0 < M by omega)
    generalize 65536 / M = u at *
    generalize 65536 % M = r at *
    generalize y / M = s at *
    generalize y % M = t at *
    subst c
    refine Nat.div_eq_of_lt_le (by nlinarith) (Nat.lt_of_mul_lt_mul_left (a := M) ?_)
    nlinarith
  rw [e]
  exact ⟨Nat.div_mul_le_self _ _, by have := Nat.div_add_mod' y M; omega⟩
/-- The residues of the bytes that are kept. -/
def Basics.keep (M : ℕ) (b : Bytes) : List ℕ := (b.filter (·.val < most M)).map (·.val % M)
theorem Basics.digits_loop_spec (b : Slice U8) (M : U32) (n : Usize) (top inv : U32) (out : alloc.vec.Vec U8) (hM : 2 ≤ M.val ∧ M.val ≤ 256)
    (hn : n.val ≤ 2 ^ 20) (ht : top.val = most M.val) (hi : inv.val = 65536 / M.val + 1) (ho : out.val.length = n.val + 1) :
    pack.digits_loop ⟨0#usize, b.len⟩ b M n top inv out 0#usize ⦃ r => r.1.val.length = n.val + 1 ∧
      r.2.val = min n.val (keep M.val (bytes b.val)).length ∧ (nats r.1.val).take r.2.val = (keep M.val (bytes b.val)).take n.val ⦄ := by
  have := @usize_big
  have hm := most_range hM
  unfold pack.digits_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × Usize) => s.1.val.length = n.val + 1 ∧
    s.2.val = min n.val (keep M.val ((bytes b.val).take k)).length ∧
    (nats s.1.val).take s.2.val = (keep M.val ((bytes b.val).take k)).take n.val) _ _ _ _ (by simp) (by simp [keep, ho]) ?_ ?_
  · rintro j it it' ⟨s, a⟩ hj ei ⟨h1, h2, h3⟩
    have hj : j.val < b.val.length := by simpa using hj
    dsimp only at h1 h2 h3
    simp only [pack.digits_loop.body, ei, bind_tc_ok, lift, alloc.vec.Vec.index_mut_slice_index, ct.open]
    refine spec_bind (slice_index b j hj) fun y hy => ?_
    have y256 : y.val < 256 := (byte y).isLt
    obtain ⟨r1, r2⟩ := residue_byte M.val hM.2 hM.1 y.val y256
    have i32 : 65536 / M.val ≤ 32768 := Nat.div_le_of_le_mul (by omega)
    step as ⟨i2, e2⟩
    have e2 : i2.val = y.val * (65536 / M.val + 1) / 2 ^ 16 := by
      rw [e2, core.num.U32.wrapping_mul_val_eq, hi, Scalar.size_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
      · simp
      · show y.val * _ < 2 ^ 32
        nlinarith
    refine spec_bind (vec_mut s a (by omega)) fun ⟨_, back⟩ ⟨_, hback⟩ => ?_
    step as ⟨i7, e7⟩
    have e7 : i7.val = if y.val < most M.val then 1 else 0 := by
      rw [e7, ← ht]
      exact Scalar.top_of_sub (k := 31) rfl (show y.val < 2 ^ 31 by omega) (by omega)
    have e10 : (UScalar.cast .Usize i7 &&& core.convert.num.FromUsizeBool.from (decide (a < n))).val =
        if y.val < most M.val ∧ a.val < n.val then 1 else 0 := by
      rw [UScalar.val_and, bool_size, show (UScalar.cast .Usize i7).val = i7.val by simp, e7]
      by_cases c : y.val < most M.val <;> by_cases d : a.val < n.val <;> simp [c, d]
    step as ⟨a', ea⟩
    · rw [e10]; split_ifs <;> omega
    rw [e10] at ea
    have e5 : (UScalar.cast .U8 (core.num.U32.wrapping_sub (core.convert.num.FromU32U8.from y)
        (core.num.U32.wrapping_mul i2 M))).val = y.val % M.val := by
      have z : (core.num.U32.wrapping_mul i2 M).val = y.val * (65536 / M.val + 1) / 2 ^ 16 * M.val := by
        rw [core.num.U32.wrapping_mul_val_eq, e2, Scalar.size_eq]
        exact Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)
      rw [UScalar.cast_val_eq, core.num.U32.wrapping_sub_val_eq, z, Scalar.size_eq, ← r2]
      show (y.val + (2 ^ 32 - _)) % 2 ^ 32 % 2 ^ 8 = _
      omega
    have ek : keep M.val ((bytes b.val).take (j.val + 1)) =
        keep M.val ((bytes b.val).take j.val) ++ if y.val < most M.val then [y.val % M.val] else [] := by
      rw [take_succ_get _ _ (by simpa using hj), bytes_get, ← hy, keep, List.filter_append, List.map_append, ← keep]
      split_ifs with c <;> simp [c]
    refine ⟨_, rfl, by simpa [hback] using h1, ?_, ?_⟩
    · show a'.val = _
      rw [ek, ea, List.length_append]
      split_ifs <;> simp <;> omega
    · show (nats (back _).val).take a'.val = _
      rw [hback, ek, ea, show nats (s.val.set a.val _) = (nats s.val).set a.val (y.val % M.val) by rw [← e5]; exact List.map_set ..]
      split_ifs with c d d
      · have l : (keep M.val ((bytes b.val).take j.val)).length = a.val := by omega
        generalize keep M.val ((bytes b.val).take j.val) = w at l h3 ⊢
        rw [List.take_add_one, List.take_set_of_le le_rfl, h3, List.getElem?_set_self (by simp; omega),
          List.take_of_length_le (l := w) (by omega), List.take_of_length_le (l := w ++ _) (by simp; omega)]; rfl
      · exact absurd c.1 d
      · rw [Nat.add_zero, List.take_set_of_le le_rfl, h3, List.take_append_of_le_length (by omega)]
      · rw [Nat.add_zero, List.take_set_of_le le_rfl, h3, List.append_nil]
  · rintro it it' ⟨s, a⟩ ei h
    simp only [pack.digits_loop.body, ei, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (l := bytes b.val) (by simp)] at h⟩
theorem digits_spec (b : Slice U8) (M : U32) (n : Usize) (hM : 2 ≤ M.val ∧ M.val ≤ 256) (hn : n.val ≤ 2 ^ 20) :
    pack.digits b M n ⦃ r => r.map (nats ·.val) = digits (bytes b.val) M.val n.val ⦄ := by
  have := @usize_big
  have hm := most_range hM
  have i32 : 65536 / M.val ≤ 32768 := Nat.div_le_of_le_mul (by omega)
  unfold pack.digits
  step as ⟨i, hi⟩
  step as ⟨top, ht⟩
  · rw [hi]; exact hm.2.trans (by simp [U32.max, U32.numBits])
  step as ⟨i1, h1⟩
  step as ⟨inv, hv⟩
  step as ⟨i2, h2⟩
  step as ⟨v, e, e'⟩
  step as ⟨o, ho⟩
  refine spec_bind (digits_loop_spec b M n top inv o hM hn (by rw [ht, hi]; rfl) (by rw [hv, h1]) (by rw [ho, e]; simp [h2]))
    fun ⟨s, a⟩ ⟨a1, a2, a3⟩ => ?_
  dsimp only at a1 a2 a3
  refine spec_bind (vec_mut s n (by omega)) fun ⟨_, back⟩ ⟨_, hback⟩ => ?_
  step as ⟨w, hw⟩
  unfold digits
  dsimp only
  rw [← keep]
  split_ifs with c d d
  · rw [spec_ok, Option.map_some, hw, hback, ← a3, c, List.take_set_of_le le_rfl, nats, nats, List.map_take]
  · rw [c] at a2; omega
  · exact absurd (UScalar.eq_of_val_eq (by omega)) c
  · exact (spec_ok _).2 rfl
theorem digits_range {b M n v} (hM : 0 < M) (h : digits b M n = some v) : v.length = n ∧ ∀ e ∈ v, e < M := by
  unfold digits at h
  dsimp only at h
  split_ifs at h with c
  cases h
  refine ⟨by rw [List.length_take]; omega, fun e he => ?_⟩
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take he)
  exact Nat.mod_lt _ hM
@[step] theorem nibble_spec (b : Slice U8) (p : Usize) (h : p.val / 2 < b.length) :
    view.nibble b p ⦃ r => (r.val : ℤ) = unpacked 4 (bytes b.val) p.val ∧ r.val < 16 ⦄ := by
  unfold view.nibble
  step as ⟨i, hi⟩
  refine spec_bind (slice_index b i (by rw [hi]; exact h)) fun x hx => ?_
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  have e : (i4 &&& 15#u8).val = i4.val % 2 ^ 4 := Scalar.and_low (by rfl)
  rw [e, unpacked, bitsToInteger_part, h4, h3, h2, hx, hi]
  refine ⟨congrArg _ (Nat.eq_of_testBit_eq fun q => ?_), Nat.mod_lt _ (by norm_num)⟩
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_div_two_pow, number_bit, bit_bytes]
  by_cases c : q < 4
  · rw [show (q + 4 * p.val) / 8 = p.val / 2 by omega, show (q + 4 * p.val) % 8 = 4 * (p.val % 2) + q by omega]
  · simp [c]
/-! mldsa's pack and unpack, in the terms of packed and unpacked. -/
theorem packed_length (m n : ℕ) (v : ℕ → ℤ) (_hm : 0 < m) : (packed m n v).length = 32 * m * n := by
  rw [packed, length_flatMap_const _ _ (32 * m) fun w => by rw [simpleBitPack_length, Mldsa.bitlen_mask], Vector.length_toList]
theorem unpack_entry (b : Bytes) (m l i : ℕ) (_hm : 0 < m) (hi : i < 256) :
    co (simpleBitUnpack (part b (32 * m * l) (32 * m)) (2 ^ m - 1)) i = unpacked m b (256 * l + i) := by
  rw [co, getElem!_pos _ i hi, show (simpleBitUnpack _ _)[i] = _ from simpleBitUnpack_get _ _ ⟨i, hi⟩, Mldsa.bitlen_mask, unpacked,
    bitsToInteger_part]
  refine congrArg _ (Nat.eq_of_testBit_eq fun q => ?_)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, number_bit, number_bit]
  by_cases c : q < m
  · have h1 : q + m * i < 256 * m := by nlinarith
    have h2 : q + m * (256 * l + i) = 8 * (32 * m * l) + (q + m * i) := by ring
    dsimp only
    rw [h2]
    generalize q + m * i = s at h1
    simp only [bit, part, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, show s / 8 < 32 * m by omega, if_true,
      show (8 * (32 * m * l) + s) / 8 = 32 * m * l + s / 8 by omega, show (8 * (32 * m * l) + s) % 8 = s % 8 by omega]
  · simp [c]
end Refine.RimeEarned
