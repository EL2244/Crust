import Refine.SeedEngine.Statement.Long
/-! # Residues modulo p = 1021 and their check ring

The first part of section 10 of specs/seed-engine.md, and how words read in these rings. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Rust Finset Polynomial Classical _root_.SeedEngine
open Common (Bytes)

abbrev Fs := ZMod 1021
/-- The check ring F_p[X] / (X^26 - X - 9). -/
abbrev P26 := AdjoinRoot (X ^ 26 - X - C 9 : Fs[X])
/-- The element X. -/
def genP : P26 := AdjoinRoot.root _
/-- A residue as an element of the check ring. -/
def inP (a : Fs) : P26 := AdjoinRoot.of _ a
/-- The point of holder j, and the nodes of the check. -/
def pointS (j : ℕ) : Fs := (j + 1 : ℕ)
def nodeP (i : ℕ) : P26 := i
/-- The element with these coefficients, lowest first. -/
def pOf (l : List ℕ) : P26 := (l.mapIdx fun i (x : ℕ) => (x : P26) * genP ^ i).sum
/-- The 26 coefficients of an element. -/
def pCoeffs (y : P26) : List ℕ := epsilon fun l => l.length = 26 ∧ (∀ x ∈ l, x < 1021) ∧ pOf l = y
/-- c elements from 26 coefficients each. -/
def pList (c : ℕ) (l : List ℕ) : List P26 := (List.range c).map fun i => pOf ((l.drop (26 * i)).take 26)
/-- The count values of ten bits that the bytes hold, which must lie under p. -/
def unpackS (count : ℕ) (b : Bytes) : Option (List ℕ) := (unpack 10 count b).filter fun l => ∀ x ∈ l, x < 1021

/-- **The check ring is a field** with p^26 elements and distinct nodes, and the points of n holders have unit differences. -/
def FieldP : Prop := IsField P26 ∧ Nat.card P26 = 1021 ^ 26 ∧ Nodes nodeP ∧
  ∀ n ≤ 32, ∃ π : Points (Fin n) Fs, ∀ j, π.x j = pointS j

/-- All words lie under p. -/
def RedS (l : List U32) : Prop := ∀ x ∈ l, x.val < 1021
def resS (x : U32) : Fs := x.val
/-- 26 residues as an element. -/
def elP (a : Array U32 26#usize) : P26 := pOf (nats a.val)
def elsP (l : List (Array U32 26#usize)) : List P26 := l.map elP
def RedPs (l : List (Array U32 26#usize)) : Prop := ∀ a ∈ l, RedS a.val
/-- The word r is the residue y, and the words r are the element y. -/
def IsS (r : U32) (y : Fs) : Prop := r.val < 1021 ∧ resS r = y
def IsP26 (r : Array U32 26#usize) (y : P26) : Prop := RedS r.val ∧ elP r = y
/-- The reading of an element loses nothing. -/
def FaithfulP : Prop := ∀ a : Array U32 26#usize, RedS a.val → pCoeffs (elP a) = nats a.val

/-- String number s of ten bits, three in four bytes. -/
def ten (t : Tape) (s : ℕ) : ℕ := number (Refine.Mldsa.read t (4 * (s / 3)) 4) / 2 ^ (10 * (s % 3)) % 2 ^ 10
/-- The residue that string number s of a long stream gives. -/
def shortAt (aes : Cipher) (form : seed_engine.keys.Long) (κ : Bytes) (s : ℕ) : ℕ :=
  if ten (longTape aes form κ) s < 1021 then ten (longTape aes form κ) s else spare aes form κ true s

end Refine.SeedEngine
