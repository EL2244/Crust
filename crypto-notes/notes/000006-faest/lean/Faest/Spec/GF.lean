/-!
# Polynomials over F₂ and the binary fields (spec §3.2)

A polynomial over F₂ is a natural number: bit `i` is the coefficient of `x^i`.
-/
namespace Faest

/-- XOR of `f 0, …, f (n-1)`. -/
def xorNat (n : Nat) (f : Nat → Nat) : Nat := Nat.rec 0 (fun i acc => acc ^^^ f i) n

def clmulAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, a, b, acc => clmulAux f (a <<< 1) (b >>> 1) (if b % 2 = 1 then acc ^^^ a else acc)

/-- Product in F₂[x]. -/
def clmul (a b : Nat) : Nat := clmulAux (b.log2 + 1) a b 0

def pmodAux : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f + 1, a, m => if a = 0 ∨ a.log2 < m.log2 then a else pmodAux f (a ^^^ (m <<< (a.log2 - m.log2))) m

/-- Remainder in F₂[x] (for `m ≠ 0`). -/
def pmod (a m : Nat) : Nat := pmodAux (a.log2 + 1) a m

/-- The field polynomials `P₈, P₁₂₈, …, P₇₆₈`. -/
def modulus (n : Nat) : Nat :=
  2 ^ n + match n with
    | 8 => 0x1b
    | 128 => 0x87
    | 192 => 0x87
    | 256 => 0x425
    | 384 => 0x100d
    | 576 => 0x2019
    | 768 => 0xa0011
    | _ => 0

/-- F₂[x] modulo `modulus n`. `val` is `ToBits`, the constructor is `ToField`. -/
structure GF (n : Nat) where
  val : BitVec n
  deriving DecidableEq

namespace GF
variable {n : Nat}
instance : Zero (GF n) := ⟨⟨0⟩⟩
instance : One (GF n) := ⟨⟨1⟩⟩
instance : Inhabited (GF n) := ⟨0⟩
instance : Add (GF n) := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩
instance : Mul (GF n) :=
  ⟨fun a b => ⟨BitVec.ofNat n (pmod (clmul a.val.toNat b.val.toNat) (modulus n))⟩⟩
def npow (a : GF n) : Nat → GF n
  | 0 => 1
  | k + 1 => npow a k * a
instance : HPow (GF n) Nat (GF n) := ⟨npow⟩
def ofBool (b : Bool) : GF n := if b then 1 else 0
end GF

/-! ## Bit strings and matrices over F₂ -/

/-- The `n`-bit string whose bit `i` is `f i`. -/
def bvOfFn (n : Nat) (f : Nat → Bool) : BitVec n :=
  BitVec.ofNat n (Nat.rec 0 (fun i acc => if f i then acc ||| (1 <<< i) else acc) n)

/-- Bits in little-endian order (bit `8i+j` is bit `j` of byte `i`). -/
def toBits {n : Nat} (x : BitVec n) : List Bool := (List.range n).map x.getLsbD

/-- The first `n` bits of a list (zero-padded). -/
def ofBits (n : Nat) (l : List Bool) : BitVec n := let a := l.toArray; bvOfFn n fun i => a.getD i false

/-- Matrix times vector; the matrix is given by its columns. -/
def matVec {m n : Nat} (cols : Vector (BitVec m) n) (z : BitVec n) : BitVec m :=
  Nat.rec 0 (fun j acc => if z.getLsbD j then acc ^^^ cols.getD j 0 else acc) n

/-- Inner product over F₂. -/
def dot {n : Nat} (a b : BitVec n) : Bool :=
  Nat.rec false (fun j acc => acc ^^ (a.getLsbD j && b.getLsbD j)) n

end Faest
