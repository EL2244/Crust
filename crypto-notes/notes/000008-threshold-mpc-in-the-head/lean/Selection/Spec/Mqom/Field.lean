import Faest.Spec.GF
/-! # MQOM 3.0 at level 1: parameter sets and fields -/
namespace Selection.Mqom
open Faest

/-- The sets over `F₁₆`, which serve both kinds of tree, and those over `F₂` for correlated trees and for one tree.
Definitions and statements for one kind of tree also cover the parameters for the other. -/
inductive Params where
  | fast | short | shorterCt | shorterOt

namespace Params
/-- repetitions -/
def tau : Params → Nat | fast => 17 | short => 12 | _ => 10
/-- a tree has `2 ^ ell` leaves -/
def ell : Params → Nat | fast => 8 | short => 11 | shorterCt => 12 | shorterOt => 13
/-- `w - 1` grinding bits are tested -/
def w : Params → Nat | fast => 9 | shorterCt => 18 | _ => 8
/-- bits of an element of the extension field -/
def b : Params → Nat | fast => 8 | _ => 16
/-- bits of an element of the base field -/
def base : Params → Nat | fast | short => 4 | _ => 1
/-- unknowns -/
def n : Params → Nat | fast | short => 64 | _ => 160
/-- bits of the key after its first block -/
def tail : Params → Nat | fast | short => 128 | _ => 32
/-- packed equations -/
def m (P : Params) : Nat := P.n * P.base / P.b
/-- elements of the extension field in a block -/
def eta (P : Params) : Nat := 128 / P.b
/-- entries in the lower triangle of a matrix -/
def tri (P : Params) : Nat := P.n * (P.n + 1) / 2
/-- blocks for one packed equation -/
def ne (P : Params) : Nat := (P.tri + P.n) / P.eta
end Params

/-- Blocks of 128 bits. Addition is exclusive or. -/
abbrev K := GF 128

/-- The extension field, `F₂₅₆` or `F₂₅₆[ν] / (ν² + ν + ξ⁵)`. The low byte is the constant term. -/
structure L (P : Params) where
  val : BitVec P.b
  deriving DecidableEq

def mul16 (a b : BitVec 16) : BitVec 16 :=
  let lo (x : BitVec 16) : GF 8 := ⟨x.extractLsb' 0 8⟩
  let hi (x : BitVec 16) : GF 8 := ⟨x.extractLsb' 8 8⟩
  (lo a * hi b + hi a * lo b + hi a * hi b).val ++ (lo a * lo b + hi a * hi b * ⟨0x20⟩).val

variable {P : Params} {n : Nat}

instance : Zero (L P) := ⟨⟨0⟩⟩
instance : Add (L P) := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩
instance : Mul (L P) := ⟨match P with
  | .fast => fun a b => ⟨((⟨a.val⟩ : GF 8) * ⟨b.val⟩).val⟩
  | .short | .shorterCt | .shorterOt => fun a b => ⟨mul16 a.val b.val⟩⟩

/-- `F₁₆ = F₂[ρ] / (ρ⁴ + ρ + 1)` embeds by `ρ ↦ ξ⁷ + ξ⁶ + ξ⁵`, whose powers are listed, and `F₂` as `{0, 1}`. -/
def lift (x : BitVec P.base) : L P :=
  let term (j c : Nat) : L P := if x.getLsbD j then ⟨.ofNat _ c⟩ else 0
  term 0 0x01 + term 1 0xE0 + term 2 0x5D + term 3 0xB0

/-- Coordinate `c` of the vector over the base field that two blocks encode. Of the second block only the first `tail`
bits are read. -/
def coord (u u' : K) (c : Fin P.n) : L P :=
  lift ((if P.base * c < 128 then u else u').val.extractLsb' (P.base * c % 128) P.base)

/-- The first `tail` bits, and zeros. -/
def cut (P : Params) (u : K) : K := ⟨(u.val.setWidth P.tail).setWidth 128⟩

/-- The 128 bits of a stream `u, v` that follow the first `tail` bits. The bits after them are dropped. -/
def maskShare (P : Params) (u v : K) : K := ⟨(v.val ++ u.val).extractLsb' P.tail 128⟩

/-- Element `t` of a bit string. -/
def elem (x : BitVec n) (t : Nat) : L P := ⟨x.extractLsb' (P.b * t) P.b⟩

def pack (v : Vector (L P) n) (len : Nat) : BitVec len :=
  bvOfFn len fun i => (v.getD (i / P.b) 0).val.getLsbD (i % P.b)

/-- The point of leaf `i`, by the Gray code. -/
def omega (i : Nat) : L P := ⟨.ofNat _ (i ^^^ i >>> 1)⟩

def dot (u v : Vector (L P) n) : L P := ((List.finRange n).map fun c => u[c] * v[c]).sum

def mulVec {k : Nat} (A : Vector (Vector (L P) n) k) (v : Vector (L P) n) : Vector (L P) k := A.map (dot · v)

def scale (r : L P) (v : Vector (L P) n) : Vector (L P) n := v.map (r * ·)

end Selection.Mqom
