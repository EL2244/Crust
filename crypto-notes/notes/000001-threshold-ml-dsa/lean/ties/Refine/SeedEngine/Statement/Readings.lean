import Refine.SeedEngine.Statement.Streams
import Rust.SeedEngine.Funs
/-! # How values of the crates clmul and seed-engine read as values of the specification -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Rust seed_engine

/-- Words have 64 bits. -/
def Words64 : Prop := System.Platform.numBits = 64
/-- The number that words of 64 bits hold, the low one first. -/
def wide (l : List U64) : ℕ := Nat.ofDigits (2 ^ 64) (nats l)
/-- Four words as an element of K, and eight words as a sum of products before its reduction. -/
def elK (a : Array U64 4#usize) : K := digits gen (wide a.val)
def sumK (a : Array U64 8#usize) : K := digits gen (wide a.val)
def elsK (l : List k.K) : List K := l.map elK
/-- All words lie under q. -/
def Red (l : List U32) : Prop := ∀ x ∈ l, x.val < q
def res (x : U32) : Fq := x.val
/-- Eleven residues as an element of F. -/
def elF (a : fq.F) : F := fOf (nats a.val)
def elsF (l : List fq.F) : List F := l.map elF
def RedF (l : List fq.F) : Prop := ∀ a ∈ l, Red a.val
/-- The inner product of two lists. -/
def dot {R : Type} [CommRing R] (a b : List R) : R := (List.zipWith (· * ·) a b).sum
/-- e is the field of degree m. -/
def IsSmall (e : small.Small) (m : ℕ) : Prop := Degree m ∧ e.m.val = m ∧ e.low.val = lowTerms m
/-- Bit i of some words. -/
def bit (l : List U64) (i : ℕ) : Bool := (wide l).testBit i
/-- The point in lane i of m planes with w words each. -/
def lane (m w : ℕ) (l : List U64) (i : ℕ) : K := ∑ c ∈ Finset.range m, ((bit l (64 * (c * w) + i)).toNat : K) * zeta m ^ c
/-- A result of the code against a value of the specification: the same refusal, or values that stand in the relation. -/
def Matches {α β : Type} (rel : α → β → Prop) : core.result.Result α Abort → Except Abort β → Prop
  | .Ok a, .ok b => rel a b
  | .Err e, .error e' => e = e'
  | _, _ => False
/-- A value, or the refusal e. -/
def orElse {β : Type} (e : Abort) : Option β → Except Abort β
  | some b => .ok b
  | none => .error e

end Refine.SeedEngine
