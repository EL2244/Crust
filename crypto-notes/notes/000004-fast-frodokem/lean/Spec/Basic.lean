import Isa.Abi

/-! # Lists, regions and words in memory -/

namespace FrodoAsm

abbrev Memory := Isa.Core.Mem

/-- Entry `n` of a list, and zero past its end. -/
abbrev nth {α : Type} [OfNat α 0] (n : Nat) (l : List α) : α :=
  l.getD n 0

/-- The number whose bit `i` is `f i` for `i < n`, and whose other bits are zero. -/
def bits_value (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bits_value f n ||| (f n).toNat <<< n

/-- The word of `n` bits whose bit `i` is `f i`. -/
def of_bit_fn (f : Nat → Bool) (n : Nat) : BitVec n :=
  BitVec.ofNat n (bits_value f n)

/-- The `k` low bytes of the number `n`, least significant first. -/
def le_bytes (k n : Nat) : List (BitVec 8) :=
  (List.range k).map fun i => BitVec.ofNat 8 (n >>> (8 * i))

/-- A region `(a, k)` is the `k` addresses from `a`, counted modulo `2 ^ 64`. The two regions
have no address in common. -/
def no_overlap (r1 r2 : BitVec 64 × Nat) : Prop :=
  ∀ i, i < r1.2 → ∀ j, j < r2.2 → r1.1 + BitVec.ofNat 64 i ≠ r2.1 + BitVec.ofNat 64 j

/-- Each address of the first region is an address of the second. -/
def inside (r1 r2 : BitVec 64 × Nat) : Prop :=
  ∀ i, i < r1.2 → ∃ j, j < r2.2 ∧ r1.1 + BitVec.ofNat 64 i = r2.1 + BitVec.ofNat 64 j

/-- The `k` words of eight bytes from the address `a`. -/
def memory_words (a : BitVec 64) (k : Nat) (mem : Memory) : List (BitVec 64) :=
  (List.range k).map fun i => mem.word a (8 * k) i

/-- The bytes of a list of instruction words, each word least significant byte first. -/
def Arm.bytes_of_words : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | w :: ws => le_bytes 4 w.toNat ++ bytes_of_words ws

end FrodoAsm
