import Standards.Fips204
/-! Byte strings as lists of numbers and vectors as functions, for calls of the standards in note 000014. -/
namespace OnLists
open Standards

/-- Entries count modulo 256. -/
def bytes (x : List Nat) : Bytes := x.map (.ofNat 8)
def nats (x : Bytes) : List Nat := x.map (·.toNat)
/-- The first n entries, with zeros beyond the end. -/
def fit (n : Nat) (x : List Nat) : Vector Byte n := .ofFn fun i => .ofNat 8 (x.getD i 0)
/-- The m rows of 256 values f i j, and the value at (i, j), with z outside. -/
def rows {α : Type} (m : Nat) (f : Nat → Nat → α) : Vector (Vector α 256) m := .ofFn fun i => .ofFn fun j => f i j
def cell {α : Type} {m : Nat} (z : α) (v : Vector (Vector α 256) m) (i j : Nat) : α := (v[i]?.bind (·[j]?)).getD z
/-- The 256 values f 0, ..., f 255 modulo q. -/
def poly (f : Nat → Int) : Array Int := Array.ofFn (n := 256) fun j => f j % 8380417

open Fips204 in
/-- SimpleBitPack (FIPS 204, Algorithm 16) on n values of c bits. -/
@[irreducible] def pack (c n : Nat) (f : Nat → Nat) : List Nat :=
  nats (BitsToBytes ((Vector.range n).flatMap fun i => IntegerToBits (f i) c))
open Fips204 in
/-- SimpleBitUnpack (Algorithm 18) on a string of any length: value i of c bits, with zeros beyond the end. -/
@[irreducible] def unpack (c : Nat) (v : List Nat) (i : Nat) : Nat :=
  BitsToInteger (.ofFn (n := c) fun j => (BytesToBits (bytes v))[i * c + j]?.getD false)
end OnLists
