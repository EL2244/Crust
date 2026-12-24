import Refine.MoulinMajorityFull.Proof.Keccak.Spec
import Rust.Std.Bytes
/-! # The sponge byte by byte, and Rust's lanes as a state -/
namespace Refine.MoulinMajorityFull.Keccak.Spec
open Aeneas Aeneas.Std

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

def stream (Z : State) (i : ℕ) : Fin 256 := readByte (keccakF^[i / 136] Z) (i % 136)

theorem bv_byte (x : U8) : BitVec.ofNat 64 (Rust.byte x) = x.bv.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; simp
end Refine.MoulinMajorityFull.Keccak.Spec
