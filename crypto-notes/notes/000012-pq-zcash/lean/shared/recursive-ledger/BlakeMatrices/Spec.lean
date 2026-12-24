/-! Statement-level definitions: BLAKE3 compression and the meaning of a bit matrix. The compression is Section 2.2 of the BLAKE3 paper: v is the state, m the message words, g is G, and after each round position i takes the word at position wordOrder[i]. -/
namespace BlakeCompression
abbrev W := BitVec 32
def IV : List W := [0x6A09E667#32, 0xBB67AE85#32, 0x3C6EF372#32, 0xA54FF53A#32, 0x510E527F#32, 0x9B05688C#32, 0x1F83D9AB#32, 0x5BE0CD19#32]
def wordOrder : List Nat := [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
def rd (s : List W) (i : Nat) : W := s.getD i 0#32
def g (v : List W) (a b c d : Nat) (m₀ m₁ : W) : List W :=
  let v := v.set a (rd v a + rd v b + m₀)
  let v := v.set d ((rd v d ^^^ rd v a).rotateRight 16)
  let v := v.set c (rd v c + rd v d)
  let v := v.set b ((rd v b ^^^ rd v c).rotateRight 12)
  let v := v.set a (rd v a + rd v b + m₁)
  let v := v.set d ((rd v d ^^^ rd v a).rotateRight 8)
  let v := v.set c (rd v c + rd v d)
  let v := v.set b ((rd v b ^^^ rd v c).rotateRight 7)
  v
def round (v m : List W) : List W :=
  let v := g v 0 4 8 12 (rd m 0) (rd m 1)
  let v := g v 1 5 9 13 (rd m 2) (rd m 3)
  let v := g v 2 6 10 14 (rd m 4) (rd m 5)
  let v := g v 3 7 11 15 (rd m 6) (rd m 7)
  let v := g v 0 5 10 15 (rd m 8) (rd m 9)
  let v := g v 1 6 11 12 (rd m 10) (rd m 11)
  let v := g v 2 7 8 13 (rd m 12) (rd m 13)
  let v := g v 3 4 9 14 (rd m 14) (rd m 15)
  v
def permute (m : List W) : List W := wordOrder.map (rd m)
def rounds : Nat → List W → List W → List W
  | 0, v, _ => v
  | n + 1, v, m => rounds n (round v m) (permute m)
/-- the first eight output words, with the constants iv as a parameter; the paper writes h for cv, b for len and d for flags -/
def compressIV (iv cv m : List W) (t : BitVec 64) (len flags : W) : List W :=
  let v := rounds 7 [rd cv 0, rd cv 1, rd cv 2, rd cv 3, rd cv 4, rd cv 5, rd cv 6, rd cv 7, rd iv 0, rd iv 1, rd iv 2, rd iv 3,
    t.extractLsb' 0 32, t.extractLsb' 32 32, len, flags] m
  (List.range 8).map fun i => rd v i ^^^ rd v (i + 8)
def compress := compressIV IV

/-- official vector: BLAKE3("") = af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262 (flags START|END|ROOT = 11) -/
theorem vec_empty : compress IV (List.replicate 16 0#32) 0#64 0#32 11#32 =
  [0xb94913af#32, 0xa6a1f9f5#32, 0xea4d40a0#32, 0x49c9dc36#32, 0xc925cb9b#32, 0xb712c1ad#32, 0xca939acc#32, 0x62321fe4#32] := by decide +kernel
end BlakeCompression

namespace Bits
/-- a row numeral: base-65536 digits are column+1 -/
def dec : Nat → Nat → List Nat
  | 0, _ => []
  | f+1, n => if n = 0 then [] else (n % 65536 - 1) :: dec f (n / 65536)
/-- column y is bit y/256 of word y%256 -/
def col (z : Nat → BitVec 64) (y : Nat) : Bool := (z (y % 256)).getLsbD (y / 256)
def ev (z : Nat → BitVec 64) : List Nat → Bool
  | [] => false
  | y :: l => col z y ^^ ev z l
/-- columns of row (bit i, word j) -/
def row (M : List (List Nat)) (j i : Nat) : List Nat := dec 128 ((M.getD j []).getD i 0)
def SatM (A B C : List (List Nat)) (z : Nat → BitVec 64) : Prop :=
  ∀ j, j < 256 → ∀ i, i < 64 → (ev z (row A j i) && ev z (row B j i)) = ev z (row C j i)
/-- 32-bit half q: low or high half of word q/2 -/
def half (z : Nat → BitVec 64) (q : Nat) : BitVec 32 := (z (q / 2)).extractLsb' (32 * (q % 2)) 32
def halves (z : Nat → BitVec 64) (q n : Nat) : List (BitVec 32) := (List.range' q n).map (half z)
end Bits
