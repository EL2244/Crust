import Proof.Frodo.Sponge

/-!
# Known answers of the sponge and of the matrix from SHAKE128

The values are from the `hashlib` of Python. The kernel evaluates each check.
-/

namespace FrodoAsm.FrodoTests

open Frodo Keccak

/-! The sponge with the rounds on lanes, which the kernel evaluates fast. -/

def absorb (r : Nat) : Nat → List (BitVec 64) → List (BitVec 8) → List (BitVec 64)
  | 0, s, _ => s
  | k + 1, s, p => absorb r k (keccak 24 (xor_block s (p.take r))) (p.drop r)

def emit (r : Nat) : Nat → List (BitVec 64) → Nat → List (BitVec 8)
  | 0, s, n => state_bytes s n
  | k + 1, s, n => state_bytes s r ++ emit r k (keccak 24 s) (n - r)

theorem absorb_lanes (r k s p) : absorb_steps r k s p = absorb r k s p := by
  induction k generalizing s p <;> simp_all [absorb_steps, absorb, keccak_f_eq]

theorem shake128_lanes (m : List (BitVec 8)) (n : Nat) : shake128 m n =
    emit 168 ((n - 1) / 168)
      (absorb 168 ((pad m 168 0x1f).length / 168) zero_lanes (pad m 168 0x1f)) n := by
  have e (k s n) : squeeze_steps 168 k s n = emit 168 k s n := by
    induction k generalizing s n <;> simp_all [squeeze_steps, emit, keccak_f_eq]
  rw [shake128_eq, sponge, squeeze, absorb_blocks, absorb_lanes, e]

theorem iter_p_lanes (s : List (BitVec 64)) (k : Nat) : iter_p s k = Nat.repeat (keccak 24) k s := by
  induction k <;> simp_all [iter_p, Nat.repeat, keccak_f_eq]

/-- `C[i,j]` of section 6.7.2 of the draft, before its reduction modulo `q`. -/
def shake_entry (seed : List (BitVec 8)) (n i j : Nat) : Int :=
  word (shake128 (row_input seed i) (2 * n)) j

/-- The bytes `a0` to `af`. -/
def seed : List (BitVec 8) := (List.range 16).map fun i => BitVec.ofNat 8 (0xa0 + i)

/-- The bytes `00`, `01` and so on, `n` of them. -/
def counting (n : Nat) : List (BitVec 8) := (List.range n).map (BitVec.ofNat 8)

/-- SHAKE256 of 135 bytes, where the padding is one byte, and of 136, where it is a block. -/
theorem ABSORB_BLOCKS_KAT :
    state_bytes (absorb_blocks zero_lanes (pad (counting 135) 136 0x1f) 136) 16 =
      [0xc4, 0x5d, 0xae, 0x62, 0x4a, 0xd8, 0xa2, 0xf5, 0xaa, 0x7b, 0xac, 0x9d, 0x75, 0x57, 0x73,
        0x7f] ∧
    state_bytes (absorb_blocks zero_lanes (pad (counting 136) 136 0x1f) 136) 16 =
      [0xb7, 0xff, 0x40, 0x73, 0xb3, 0xf5, 0xa8, 0xea, 0xbd, 0x6e, 0x17, 0x70, 0x5c, 0xa7, 0xf6,
        0x76] := by
  simp only [absorb_blocks, absorb_lanes]
  decide +kernel

/-- The output of SHAKE128 across the end of its first block. -/
theorem SHAKE128_SECOND_BLOCK_KAT :
    (shake128 (counting 3) 176).drop 160 =
      [0x42, 0xe1, 0x08, 0x55, 0x26, 0x0c, 0xb0, 0x2c, 0x51, 0xc3, 0x1c, 0x6b, 0xb5, 0x4f, 0x50,
        0x7b] := by
  simp only [shake128_lanes]
  decide +kernel

/-- `squeezed` from the padded block before its permutation, across the end of a block. -/
theorem SQUEEZED_KAT :
    ((squeezed (xor_block zero_lanes (pad (counting 5) 136 0x1f)) 136 272).drop 128).take 16 =
      [0xe8, 0xc4, 0x5e, 0x63, 0x25, 0xa6, 0x59, 0x1c, 0x56, 0x90, 0x73, 0xf5, 0x5a, 0xff, 0x7a,
        0x44] := by
  simp only [squeezed, iter_p_lanes]
  decide +kernel

/-- Entries of row 0 at `n = 640`. -/
theorem SHAKE_ENTRY_FIRST_KAT :
    [0, 1, 83].map (shake_entry seed 640 0) =
      [45289, 13722, 45519] := by
  simp only [List.map, shake_entry, shake128_lanes]
  decide +kernel

/-- Entries of row 975 at `n = 976`. -/
theorem SHAKE_ENTRY_ROW_KAT :
    [3, 84, 167].map (shake_entry seed 976 975) =
      [25238, 18289, 42479] := by
  simp only [List.map, shake_entry, shake128_lanes]
  decide +kernel

/-- The last entry of the row that the index 259 gives at the length `n = 176`. -/
theorem SHAKE_ENTRY_LAST_KAT :
    [175].map (shake_entry seed 176 259) =
      [33573] := by
  simp only [List.map, shake_entry, shake128_lanes]
  decide +kernel

end FrodoAsm.FrodoTests
