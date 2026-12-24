/-!
# Limb vectors: executable definitions

A field element is kept as a list of integers (limbs), least significant first. This file has the
definitions only and imports nothing, so that word-level code can be proved against them;
the theorems are in the other files of this directory.
-/
namespace NistP.Limbs

/-- The value of limbs in the uniform radix `B`: `x₀ + B x₁ + B² x₂ + …`. -/
def horner (B : Int) : List Int → Int
  | [] => 0
  | x :: xs => x + B * horner B xs

/-- The same for natural numbers, for example 64-bit words with `B = 2^64`. -/
def hornerN (B : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + B * hornerN B xs

/-- `f 0 + f 1 + … + f (n - 1)`. -/
def sumTo {P : Type} [Add P] [OfNat P 0] (n : Nat) (f : Nat → P) : P :=
  match n with
  | 0 => 0
  | n + 1 => sumTo n f + f n

/-- The value of `L` limbs `x 0 .. x (L - 1)` at bit positions `e 0 .. e (L - 1)`. -/
def valAt (L : Nat) (e : Nat → Nat) (x : Nat → Int) : Int :=
  sumTo L fun i => x i * 2 ^ e i

/-- A list read as a limb vector; zero beyond its end. -/
def ofList (l : List Int) : Nat → Int := fun i => l.getD i 0

/-- The first `L` limbs as a list. -/
def toList (L : Nat) (x : Nat → Int) : List Int := (List.range L).map x

/-! ## Mixed radix for a modulus `2^N - 1` -/

/-- The bit position of limb `i` of `L`: `⌈N i / L⌉`. -/
def mixPos (N L i : Nat) : Nat := (N * i + (L - 1)) / L

/-- The width of limb `i`. -/
def mixWidth (N L i : Nat) : Nat := mixPos N L (i + 1) - mixPos N L i

/-- The exponent of limb `i` in the ring `ℤ[t]/(t^L - 2)`: `L ⌈N i / L⌉ - N i`. -/
def mixIdx (N L i : Nat) : Nat := L * mixPos N L i - N * i

/-- The factor, 1 or 2, with which the product of limbs `i` and `j` enters limb `(i + j) % L`. -/
def mixWrap (N L i j : Nat) : Int := if L ≤ mixIdx N L i + mixIdx N L j then 2 else 1

/-- The value of a mixed-radix limb vector. -/
def mixVal (N L : Nat) (x : Nat → Int) : Int := valAt L (mixPos N L) x

section Products
/-! Products are defined for any type `V` of factors and `P` of sums of products. The theorems on values
take the integers for both. -/
variable {V P : Type} [HMul V V P] [Add P] [OfNat P 0] [HMul Int P P]

/-- Column `k` of the product of two mixed-radix limb vectors, already folded modulo `2^N - 1`. -/
def mixMul (N L : Nat) (a b : Nat → V) (k : Nat) : P :=
  sumTo L fun i => mixWrap N L i ((k + L - i) % L) * (a i * b ((k + L - i) % L))

/-- Column `k` of the product in `ℤ[t]/(t^L - c)`, limbs in the order of the powers of `t`. -/
def wrapMul (c : Int) (L : Nat) (a b : Nat → V) (k : Nat) : P :=
  sumTo L fun i => if i ≤ k then a i * b (k - i) else c * (a i * b (k + L - i))

/-- Column `k` (of `2 L - 1`) of the plain schoolbook product. -/
def schoolMul (L : Nat) (a b : Nat → V) (k : Nat) : P :=
  sumTo L fun i => if i ≤ k ∧ k - i < L then a i * b (k - i) else 0

end Products

/-! ## Carries -/

/-- One parallel carry: every limb keeps its low `w i` bits and takes the high part of the limb
below; limb 0 takes `c` times the high part of the top limb. -/
def parCarry (c : Int) (L : Nat) (w : Nat → Nat) (x : Nat → Int) (i : Nat) : Int :=
  x i % 2 ^ w i + if i = 0 then c * (x (L - 1) / 2 ^ w (L - 1)) else x (i - 1) / 2 ^ w (i - 1)

/-- The same with rounding to nearest, for signed limbs: the part kept lies in
`[-2^(w-1), 2^(w-1))`. -/
def parCarryC (c : Int) (L : Nat) (w : Nat → Nat) (x : Nat → Int) (i : Nat) : Int :=
  let hi := fun j => (x j + 2 ^ (w j - 1)) / 2 ^ w j
  x i - hi i * 2 ^ w i + if i = 0 then c * hi (L - 1) else hi (i - 1)

/-- The carry into limb `i` of a full carry chain that starts at limb 0 with the carry `c₀`. -/
def rippleIn (w : Nat → Nat) (x : Nat → Int) (c₀ : Int) : Nat → Int
  | 0 => c₀
  | i + 1 => (x i + rippleIn w x c₀ i) / 2 ^ w i

/-- Limb `i` after the full carry chain. -/
def ripple (w : Nat → Nat) (x : Nat → Int) (c₀ : Int) (i : Nat) : Int :=
  (x i + rippleIn w x c₀ i) % 2 ^ w i

/-- The usual end of a multiplication: a full carry chain through all limbs, the carry out times `c` into limb 0,
and one more carry from limb 0 to limb 1. -/
def closeCarry (c : Int) (L : Nat) (w : Nat → Nat) (x : Nat → Int) (i : Nat) : Int :=
  let y₀ := ripple w x 0 0 + c * rippleIn w x 0 L
  if i = 0 then y₀ % 2 ^ w 0 else if i = 1 then ripple w x 0 1 + y₀ / 2 ^ w 0 else ripple w x 0 i

/-! ## The same on bounds -/

/-- Lower bound of `parCarry` on limbs that are at least `A`. -/
def parCarryLo (c : Int) (L : Nat) (w : Nat → Nat) (A : Nat → Int) (i : Nat) : Int :=
  if i = 0 then c * (A (L - 1) / 2 ^ w (L - 1)) else A (i - 1) / 2 ^ w (i - 1)

/-- Upper bound of `parCarry` on limbs that are at most `B`. -/
def parCarryHi (c : Int) (L : Nat) (w : Nat → Nat) (B : Nat → Int) (i : Nat) : Int :=
  2 ^ w i - 1 + if i = 0 then c * (B (L - 1) / 2 ^ w (L - 1)) else B (i - 1) / 2 ^ w (i - 1)

/-- Bound of the size of `parCarryC` on limbs that are at most `B` in size. -/
def parCarryCHi (c : Int) (L : Nat) (w : Nat → Nat) (B : Nat → Int) (i : Nat) : Int :=
  let hi := fun j => (B j + 2 ^ (w j - 1)) / 2 ^ w j
  2 ^ (w i - 1) + if i = 0 then c * hi (L - 1) else hi (i - 1)

/-- Upper bound of `closeCarry` on limbs in `[0, B]`. -/
def closeCarryHi (c : Int) (L : Nat) (w : Nat → Nat) (B : Nat → Int) (i : Nat) : Int :=
  if i = 0 then 2 ^ w 0 - 1
  else if i = 1 then 2 ^ w 1 - 1 + (2 ^ w 0 - 1 + c * rippleIn w B 0 L) / 2 ^ w 0 else 2 ^ w i - 1

/-! ## The 52-bit multiply-add instructions -/

/-- What `vpmadd52luq` adds: the low 52 bits of the product of the operands' low 52 bits. -/
def lo52 (a b : Nat) : Nat := (a % 2 ^ 52 * (b % 2 ^ 52)) % 2 ^ 52

/-- What `vpmadd52huq` adds: the high 52 bits of that product. -/
def hi52 (a b : Nat) : Nat := (a % 2 ^ 52 * (b % 2 ^ 52)) / 2 ^ 52

end NistP.Limbs
