import Fips204.Statement.Keccak
import Rust.Std.Spec
import Fips204.Proof.Keccak
/-! # Lanes, bytes and words of a state of Keccak -/
namespace Refine.MoulinCore.Keccak
open Aeneas Aeneas.Std Rust
open Fips204.Keccak
open Common (Bytes)

theorem lane_ext {A B : State} (h : ∀ l < 25, lane A l = lane B l) : A = B :=
  Vector.ext fun l hl => by simpa [lane, hl] using h l hl
theorem lane_set (A : State) (i l : ℕ) (v : Lane) :
    lane (A.setIfInBounds i v) l = if i = l ∧ l < 25 then v else lane A l := by
  unfold lane
  rw [Vector.getElem?_setIfInBounds]
  by_cases h : i = l
  · subst h; by_cases h' : i < 25 <;> simp [h']
  · simp [h]
theorem lane_cells (f : ℕ → ℕ → Lane) (l : ℕ) (h : l < 25) : lane (cells f) l = f (l % 5) (l / 5) := by simp [lane, cells, h]
theorem xorByte_zero (A : State) (i : ℕ) : xorByte A i 0 = A := lane_ext fun l hl => by
  rw [xorByte, lane_set]; split_ifs with h
  · rw [h.1]; simp
  · rfl
theorem xorByte_twice (A : State) (i : ℕ) (a b c : Fin 256) (h : BitVec.ofNat 64 c = BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b) :
    xorByte (xorByte A i a) i b = xorByte A i c := lane_ext fun l hl => by
  simp only [xorByte, lane_set, h]
  split_ifs with h1 h2 <;> simp_all [BitVec.xor_assoc, BitVec.shiftLeft_xor_distrib]
/-- The bytes that a state gives at a rate of 136 bytes. -/
def stream (Z : State) (i : ℕ) : Fin 256 := readByte (keccakF^[i / 136] Z) (i % 136)
theorem bv_byte (x : U8) : BitVec.ofNat 64 (byte x) = x.bv.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; simp
/-- The state with the bytes w added from place p on. -/
def xorAt (A : State) (p : ℕ) (w : Bytes) : State := (w.zipIdx p).foldl (fun A x => xorByte A x.2 x.1) A
theorem xorAt_nil (A p) : xorAt A p [] = A := rfl
theorem xorAt_snoc (A p w b) : xorAt A p (w ++ [b]) = xorByte (xorAt A p w) (p + w.length) b := by
  simp [xorAt, List.zipIdx_append]
theorem xorAt_one (A p b) : xorAt A p [b] = xorByte A p b := rfl
theorem xorAt_word_aux (A : State) (l : ℕ) (w : Bytes) (h : w.length ≤ 8) : ∃ v : Lane,
    xorAt A (8 * l) w = A.setIfInBounds l (lane A l ^^^ v) ∧ ∀ j < 64, v.getLsbD j = (w.getD (j / 8) 0).val.testBit (j % 8) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0, lane_ext fun i hi => by rw [xorAt_nil, lane_set]; split_ifs with e <;> simp [e], fun j _ => by simp⟩
  | append_singleton w b ih =>
    simp only [List.length_append, List.length_singleton] at h
    obtain ⟨v, h1, h2⟩ := ih (by omega)
    refine ⟨v ^^^ BitVec.ofNat 64 b <<< (8 * w.length), lane_ext fun i hi => ?_, fun j hj => ?_⟩
    · rw [xorAt_snoc, h1, xorByte, show (8 * l + w.length) / 8 = l by omega, show (8 * l + w.length) % 8 = w.length by omega]
      simp only [lane_set]
      split_ifs with e1 e2 <;> simp_all [BitVec.xor_assoc]
    · rw [BitVec.getLsbD_xor, h2 j hj, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
      rcases lt_trichotomy (j / 8) w.length with c | c | c
      · rw [List.getD_append _ _ _ _ c]; simp [show j < 8 * w.length by omega]
      · rw [List.getD_eq_default _ _ c.ge, List.getD_append_right _ _ _ _ c.ge, c, Nat.sub_self,
          show j - 8 * w.length = j % 8 by omega]
        simp [hj, show ¬ j < 8 * w.length by omega, show j % 8 < 64 by omega]
      · rw [List.getD_eq_default _ _ c.le, List.getD_eq_default _ _ (by simp; omega),
          Nat.testBit_lt_two_pow (x := b.val) (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (n := 2) (i := 8) (by omega) (by omega)))]
        simp
theorem word_bit (a : Array U8 8#usize) (j : ℕ) (hj : j < 64) :
    (core.num.U64.from_le_bytes a).bv.getLsbD j = ((bytes a.val).getD (j / 8) 0).val.testBit (j % 8) := by
  have hl : a.val.length = 8 := by simp
  have := BitVec.fromLEBytes_getElem! (a.val.map U8.bv) j
  have hj8 : j / 8 < a.val.length := by omega
  rw [getElem!_pos (a.val.map U8.bv) _ (by simpa using hj8), getElem!_pos _ _ (by simp; omega)] at this
  rw [List.getD_eq_getElem _ _ (by simpa using hj8)]
  simp only [bytes, List.getElem_map, byte_val]
  show (BitVec.cast (show 8 * (a.val.map U8.bv).length = 64 by simp) (BitVec.fromLEBytes (a.val.map U8.bv))).getLsbD j = _
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_eq_getElem (by rw [List.length_map, hl]; omega), this]
  simp [Byte.testBit]
end Refine.MoulinCore.Keccak
