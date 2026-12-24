import Refine.SeedEngine.Statement.Long
import Refine.SeedEngine.Statement.Galois
/-! # Residues modulo P and the field of P^6 elements

Section 1 of specs/serac.md, on values modulo P. The prime (wideP) and the draw from strings of eight bytes (belowWide,
manyBelowWide) are those of Statement.Long. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Rust Finset Polynomial _root_.SeedEngine
open Common (Bytes)

abbrev Fp := ZMod wideP
/-- The field F_P[X] / (X^6 - 7). -/
abbrev Six := AdjoinRoot (X ^ 6 - C 7 : Fp[X])
/-- The element X, and a residue as an element. -/
def genS : Six := AdjoinRoot.root _
def inSix (a : Fp) : Six := AdjoinRoot.of _ a
/-- The point of holder j, and the nodes of the check. -/
def pointP (j : ℕ) : Fp := (j + 1 : ℕ)
def nodeSix (i : ℕ) : Six := i
/-- The element with these six coefficients, lowest first, and the coefficients of an element. -/
def sixFrom (l : List ℕ) : Six := ∑ i ∈ range 6, (l[i]! : Six) * genS ^ i
def sixCoeffs (y : Six) : List ℕ := Classical.epsilon fun l => l.length = 6 ∧ (∀ x ∈ l, x < wideP) ∧ sixFrom l = y

/-! ## Byte forms -/
/-- Residues in 49 bits each, the 37 bytes of an element, and a list of elements as one packed vector. -/
def pBytes (l : List Fp) : Bytes := pack 49 (l.map ZMod.val)
def sixBytes (y : Six) : Bytes := pack 49 (sixCoeffs y)
def sixesBytes (l : List Six) : Bytes := pack 49 (l.flatMap sixCoeffs)
/-- The residues that the bytes hold, unless they have another length, a fill bit is set or a value is P or more. -/
def unpackP (count : ℕ) (b : Bytes) : Option (List ℕ) := (unpack 49 count b).filter fun l => ∀ x ∈ l, x < wideP
/-- Residues, or the coefficients of elements with 37 bytes for each six. -/
def packPrimes (whole : Bool) (l : List ℕ) : Bytes :=
  if whole then (List.range (l.length / 6)).flatMap fun i => pack 49 ((l.drop (6 * i)).take 6) else pack 49 l
def unpackPrimes (whole : Bool) (count : ℕ) (b : Bytes) : Option (List ℕ) :=
  if whole then
    if b.length = 37 * count then ((List.range count).mapM fun i => unpackP 6 ((b.drop (37 * i)).take 37)).map List.flatten else none
  else unpackP count b

/-! ## Readings -/
/-- All words lie under P. -/
def RedP (l : List U64) : Prop := ∀ x ∈ l, x.val < wideP
def resP (x : U64) : Fp := x.val
/-- The word r is the residue y. -/
def IsP (r : U64) (y : Fp) : Prop := r.val < wideP ∧ resP r = y
/-- Six words as an element. -/
def elSix (a : Array U64 6#usize) : Six := ∑ i ∈ range 6, inSix (resP a.val[i]!) * genS ^ i
def elsSix (l : List (Array U64 6#usize)) : List Six := l.map elSix
def RedSix (l : List (Array U64 6#usize)) : Prop := ∀ a ∈ l, RedP a.val
/-- The words r are the element y. -/
def IsSix (r : Array U64 6#usize) (y : Six) : Prop := RedP r.val ∧ elSix r = y

/-- **The rings are those of specs/serac.md.** P is a prime of 49 bits, Six is a field with P^6 elements, the nodes are distinct, and the
points of up to 32 holders are those of the model. Each element has its coefficients, and the reading of six words loses nothing. -/
def PrimeFields : Prop :=
  wideP.Prime ∧ 2 ^ 48 < wideP ∧ wideP < 2 ^ 49 ∧ IsField Six ∧ Nat.card Six = wideP ^ 6 ∧ genS ^ 6 = 7 ∧ Nodes nodeSix ∧
  (∀ n ≤ 32, ∃ π : Points (Fin n) Fp, ∀ j, π.x j = pointP j) ∧
  (∀ y, (sixCoeffs y).length = 6 ∧ (∀ x ∈ sixCoeffs y, x < wideP) ∧ sixFrom (sixCoeffs y) = y) ∧
  (∀ a, elSix a = sixFrom (nats a.val)) ∧ (∀ a, RedP a.val → sixCoeffs (elSix a) = nats a.val) ∧
  ∀ a b, RedP a.val → RedP b.val → elSix a = elSix b → a = b

end Refine.SeedEngine
