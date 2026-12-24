import Standards.Fips202.Functions
/-!
# The functions of FIPS 202, for any round function

The round function is a parameter, `Perm`, of the contracts. It acts on 25 lanes of 64 bits; `real` is that of the standard.
-/
namespace PQ.Spec
open Standards Standards.Fips202

abbrev Byte := BitVec 8
abbrev Lane := BitVec 64

/-- A string as an array of the length that the standard fixes. The contracts apply it to strings of that length. -/
def fit (n : Nat) (b : List Byte) : Vector Byte n := .ofFn fun i => b.getD i 0

namespace Keccak

/-- Lane `(x, y)` has index `x + 5 y`. -/
abbrev State := List Lane

def toArray (a : State) : StateArray 1600 := array fun x y z => (a.getD (x + 5 * y) 0).getLsbD z
def ofArray (A : StateArray 1600) : State :=
  (List.finRange 5).flatMap fun y => (List.finRange 5).map fun x => .ofNat 64 (natOfBitsLsb (Fips202.Lane A x y))

/-- Any function on states, for each round constant. Any function π is `permute` for some choice: π in the first round, the identity in the others. -/
class _root_.PQ.Perm where
  round : State → Lane → State
  length : ∀ a rc, (round a rc).length = 25

/-- The round of the standard, with the constant that ι adds as an argument. -/
@[instance_reducible] def real : Perm := ⟨fun a rc => (ofArray (χ (π (ρ (θ (toArray a)))))).modify 0 (· ^^^ rc), fun _ _ => by simp [ofArray]; rfl⟩

/-- The constants of the 24 rounds. The claim `fips202` says that with them `permute` under `real` is KECCAK-p[1600, 24]. -/
def roundConstants : List Lane := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

variable [Perm]

def permute (a : State) : State := roundConstants.foldl Perm.round a

/-- `permute` on strings of bits. -/
def permutation (S : Vector Bool 1600) : Vector Bool 1600 := toBitString (toArray (permute (ofArray (toStateArray S))))

/-! The states of the sponge, which Algorithm 8 does not return. -/

/-- The number whose bytes, least significant first, are `b`. -/
def little (b : List Byte) : Nat := b.foldr (fun x n => x.toNat + 256 * n) 0

/-- The lanes of a block, extended with zeros. -/
def lanes (block : List Byte) : State :=
  (List.range 25).map fun i => BitVec.ofNat 64 (little ((block.drop (8 * i)).take 8))

def zero : State := List.replicate 25 0

def absorbBlock (a : State) (block : List Byte) : State := permute (List.zipWith (· ^^^ ·) a (lanes block))

/-- The message, the suffix with the first bit of pad10*1, zeros, and its last bit. -/
def pad (rate : Nat) (suffix : Byte) (m : List Byte) : List Byte :=
  let z := rate - 1 - m.length % rate
  if z = 0 then m ++ [suffix ||| 0x80] else m ++ [suffix] ++ List.replicate (z - 1) 0 ++ [0x80]

def absorb (rate : Nat) (p : List Byte) : State :=
  (List.range (p.length / rate)).foldl (fun a i => absorbBlock a ((p.drop (rate * i)).take rate)) zero

end Keccak

/-- KECCAK[c] of 5.2, with `permutation` in the place of KECCAK-p[1600, 24]. -/
def keccak [Perm] (c : Nat) (N : Bits) (d : Nat) (h : 0 < c ∧ c < 1600 := by decide) : Vector Bool d :=
  SPONGE Keccak.permutation pad10s1 (1600 - c) N d (by omega)

/-- The functions of 6.1 and 6.2 that FIPS 203 and 204 call, over `keccak`. -/
instance functions [Perm] : Functions where
  SHA3_256 M := keccak 512 (M ++ [0, 1]) 256
  SHA3_512 M := keccak 1024 (M ++ [0, 1]) 512
  SHAKE128 M d := keccak 256 (M ++ [1, 1, 1, 1]) d
  SHAKE256 M d := keccak 512 (M ++ [1, 1, 1, 1]) d
  extend _ _ _ _ _ _ := by simp only [keccak, getElem_SPONGE, and_self]

end PQ.Spec
