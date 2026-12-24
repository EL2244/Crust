import Rep3.Spec.Circuit
import Rep3.Spec.Keccak
import Faest.Spec.Scheme
/-!
# The circuit for `H₅`, and the gadget "Two rounds of Keccak in one" (`app:mpc-listing`)

Where the paper is silent this follows `tf-circuit/src/keccak.rs`: which rounds are paired, and which ANDs are left out.
-/
namespace Faest.Rep3
open List (range)
namespace Keccak

/-! ## The layers of a round, bit by bit -/

/-- A state, as a string of which the first 1600 bits count. -/
abbrev Cube := Nat → Bool

/-- The place of `A[x, y, z]` in that string. -/
def index (x y z : Nat) : Nat := 64 * (5 * (y % 5) + x % 5) + z % 64
/-- The string with `f x y z` in that place. -/
def cube {α : Type} (f : (x y z : Nat) → α) (i : Nat) : α := f (i / 64 % 5) (i / 320 % 5) (i % 64)

def column (A : Cube) (x z : Nat) : Bool :=
  A (index x 0 z) ^^ A (index x 1 z) ^^ A (index x 2 z) ^^ A (index x 3 z) ^^ A (index x 4 z)

def offset (x y : Nat) : Nat :=
  ([[0, 1, 62, 28, 27], [36, 44, 6, 55, 20], [3, 10, 43, 25, 39], [41, 45, 15, 21, 8], [18, 2, 61, 56, 14]].getD y []).getD x 0

/-- The constant term of `x^t` modulo `x⁸ + x⁶ + x⁵ + x⁴ + 1`. -/
def rc (t : Nat) : Bool := (pmod (2 ^ t) 0x171).testBit 0
def roundConstant (n i : Nat) : Bool := (range 7).any fun j => i + 1 = 2 ^ j && rc (j + 7 * n)

def theta (A : Cube) : Cube := cube fun x y z => A (index x y z) ^^ column A (x + 4) z ^^ column A (x + 1) (z + 63)
def rho (A : Cube) : Cube := cube fun x y z => A (index x y (z + 64 - offset x y))
def pi (A : Cube) : Cube := cube fun x y z => A (index (x + 3 * y) x z)
def chi (A : Cube) : Cube := cube fun x y z => A (index x y z) ^^ (!A (index (x + 1) y z) && A (index (x + 2) y z))
def iota (n : Nat) (A : Cube) : Cube := fun i => A i ^^ roundConstant n i

def linear (A : Cube) : Cube := pi (rho (theta A))

def rate : Nat := 1344

/-- The suffix of SHAKE, and `pad10*1`. -/
def padding (length : Nat) : Bits := [true, true, true, true, true] ++ List.replicate (rate - 1 - (length + 5) % rate) false ++ [true]

/-! ## The gadgets -/

def everywhere : List Nat := range 1600

/-- `k` places further along the row. -/
def along (k : Nat) : Nat → Nat := cube fun x y z => index (x + k) y z

/-- Bit `i` of `χ` is this plus the product of the bits `along 1 i` and `along 2 i`. -/
def linearPart (A : Cube) (i : Nat) : Bool := A (along 0 i) ^^ A (along 2 i)

/-- `χ(x)` in round `t`, with the products at the places `ands` only. -/
def chiCircuit (t : Nat) (ands : List Nat) (x : Sec Cube) : Build (Sec Cube) := do
  let z ← Build.each (fun i s => linearPart (x s) i)
    (fun i => mulBits t (x · (along 1 i)) (x · (along 2 i)) fun s => linearPart (x s) i) ands
  pure fun s i => z i s

/-- `χ(x)` by masked products in round `t`, with its linear part as the addend. -/
def maskedChi (t : Nat) (x : Sec Cube) : Build (Held Cube) := do
  let z ← Build.each (fun _ => ⟨fun _ => false, fun _ => false⟩)
    (fun i => maskedBits t (x · (along 1 i)) (x · (along 2 i)) fun s => linearPart (x s) i) everywhere
  pure ⟨fun s i => (z i).m s, fun s i => (z i).r s⟩

/-- `χ(m + r)` is affine in `r` and `image = χ(r)`. -/
def shiftedChi (m r image : Cube) : Cube := fun i =>
  chi m i ^^ image i ^^ (m (along 1 i) && r (along 2 i)) ^^ (m (along 2 i) && r (along 1 i))

/-- Keccak's round `n`, in round `t` of the listing. -/
def plainRound (t : Nat) (ands : List Nat) (n : Nat) (A : Sec Cube) : Build (Sec Cube) := do
  let y ← chiCircuit t ands fun s => linear (A s)
  pure fun s => iota n (y s)

/-- Keccak's round `n` on a held state. Its products are prepared in round `t₀`. -/
def heldRound (t₀ : Nat) (ands : List Nat) (n : Nat) (h : Held Cube) : Build (Sec Cube) := do
  let image ← chiCircuit t₀ ands fun s => linear (h.r s)
  pure fun s => iota n (shiftedChi (linear (h.m s)) (linear (h.r s)) (image s))

/-- The gadget: Keccak's rounds `n` and `n + 1`, prepared in round `t₀` and published in round `t`. -/
def twoRounds (t₀ t n : Nat) (h : Held Cube) : Build (Held Cube) := do
  let A ← heldRound t₀ everywhere n h
  let y ← maskedChi t fun s => linear (A s)
  pure ⟨fun s => iota (n + 1) (y.m s), y.r⟩

/-! ## `H₅` -/

/-- The eleven bits whose sum is bit `i` after `θ`, `ρ` and `π`. -/
def sources (i : Nat) : List Nat :=
  i |> cube (fun x y z => index (x + 3 * y) x z) |> cube (fun x y z => index x y (z + 64 - offset x y))
    |> cube fun x y z => index x y z :: [0, 1, 2, 3, 4].flatMap fun y' => [index (x + 4) y' z, index (x + 1) y' (z + 63)]

/-- The label is bits 160 to 287 of the input. -/
def seesLabel (i : Nat) : Bool := (sources i).any fun j => 160 ≤ j ∧ j < 288
/-- The ANDs of the first round that have two secret operands. -/
def firstAnds : List Nat := everywhere.filter fun i => seesLabel (along 1 i) && seesLabel (along 2 i)
/-- The ANDs of the last round but one that reach the ten bits of output. -/
def lateAnds : List Nat := ((range 10).flatMap fun i => (range 3).flatMap fun k => sources (along k i)).eraseDups

def iterate {α : Type} (f : Nat → α → Build α) (a : α) : Nat → Build α
  | 0 => pure a
  | n + 1 => iterate f a n >>= f n

/-- Keccak's rounds 0 to 22, one at a time. -/
def directRounds (t : Nat) (h : Held Cube) : Build (Sec Cube) := do
  let A ← heldRound t firstAnds 0 h
  let A ← iterate (fun j => plainRound (t + 1 + j) everywhere (j + 1)) A 21
  plainRound (t + 22) lateAnds 22 A

/-- The same by eleven gadgets. All twelve even rounds are prepared in round `t`. -/
def maskedRounds (t : Nat) (h : Held Cube) : Build (Sec Cube) := do
  let h ← iterate (fun j => twoRounds t (t + 1 + j) (2 * j)) h 11
  heldRound t everywhere 22 h

/-- The one block of input, as its public bits plus the label. -/
def block (C : Ctx) (iv : BitVec 128) (e : Nat) (lab : Sec C.Key) : Held Cube :=
  ⟨fun _ i => (C.h5Input iv e 0 ++ toBits (domain .H5) ++ padding 296).getD i false, fun s i => 160 ≤ i && (lab s).getLsbD (i - 160)⟩

end Keccak
open Keccak

def h5Rounds (masked : Bool) : Nat := if masked then 13 else 24

def h5Circuit (C : Ctx) (masked : Bool) (t : Nat) (iv : BitVec 128) (e : Nat) (lab : Sec C.Key) : Build (Sec (BitVec 10)) := do
  let A ← (if masked then maskedRounds else directRounds) t (block C iv e lab)
  let A ← plainRound (t + (h5Rounds masked - 1)) (range 10) 23 A
  pure fun s => bvOfFn 10 (A s)

/-- The gadget takes one round and three bits for each bit of the state. Without it, 624 calls of `H₅` have the 22 million ANDs of
`tab:circuit`. Proved in `Rep3/Circuit/KeccakCost.lean`. -/
def KeccakCosts : Prop :=
  (∀ t₀ t n h stage i, let N := ((twoRounds t₀ t n h).run stage i).2
    N.bits = 3 * 1600 ∧ ∀ g ∈ N, g.2.round = if g.2.masked then t else t₀) ∧
  ∀ C masked t iv e lab stage i, let N := ((h5Circuit C masked t iv e lab).run stage i).2
    N.bits = (if masked then 54410 else 34982) ∧ ∀ g ∈ N, t ≤ g.2.round ∧ g.2.round < t + h5Rounds masked

end Faest.Rep3
