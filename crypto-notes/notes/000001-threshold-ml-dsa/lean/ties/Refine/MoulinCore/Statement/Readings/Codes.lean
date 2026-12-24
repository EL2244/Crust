import Refine.MoulinCore.Statement.Readings.Fields
import MoulinMajority.Model.Bytes.Encoding
open MoulinMajority
/-! # Encoded parts and packed values -/
noncomputable section
namespace Refine.Moulin
open Aeneas Aeneas.Std moulin_core
open Common (Bytes)
namespace Code
/-- The bytes in which left_encode writes x. -/
def digits (x : ℕ) : ℕ := x.log2 / 8 + 1
/-- The bytes from place a up to place b. -/
def between (y : Bytes) (a b : ℕ) : Bytes := (y.drop a).take (b - a)
/-- The bit length of each part fits 64 bits. -/
def ShortParts (p : List Bytes) : Prop := ∀ s ∈ p, s.length < 2 ^ 61
/-- The length of the encoding of parts of these lengths. -/
def total (l : List ℕ) : ℕ := (l.map fun n => 1 + digits (8 * n) + n).sum
end Code
open Refine.Moulin.Code
/-- The room that encode sets aside for these parts. -/
def Code.roomOf (p : List Bytes) : ℕ := (p.map fun s => s.length + 9).sum
/-- The span lies within the bytes y and holds s there. -/
def SpanIs (y : Bytes) (a : hash.Span) (s : Bytes) : Prop :=
  a.start.val ≤ a.end.val ∧ a.end.val ≤ y.length ∧ between y a.start.val a.end.val = s
def Parts (y : Bytes) (l : List hash.Span) (p : List Bytes) : Prop := List.Forall₂ (SpanIs y) l p
/-- What a decoder gives on y: the places of the short parts that meet P and have y as their encoding, if there are such
parts. -/
def Decodes (P : List Bytes → Prop) (y : Bytes) (r : Option (alloc.vec.Vec hash.Span)) : Prop :=
  r.elim (∀ p, ShortParts p → P p → encode p ≠ y) fun l => ∃ p, Parts y l.val p ∧ ShortParts p ∧ P p ∧ encode p = y
namespace Bits
/-- The h bits of x from bit a on, the number whose digits of b bits are l, and the number that bytes spell, lowest first. -/
def win (x a h : ℕ) : ℕ := x / 2 ^ a % 2 ^ h
def packed (b : ℕ) (l : List ℕ) : ℕ := Nat.ofDigits (2 ^ b) l
def num (y : Bytes) : ℕ := packed 8 (y.map (·.val))
/-- The bytes that hold the values l with b bits each, and the n values of b bits that bytes hold. -/
def wrote (b : ℕ) (l : List ℕ) : Bytes := le ((b * l.length + 7) / 8) (packed b l)
def taken (b n : ℕ) (y : Bytes) : List ℕ := List.ofFn fun i : Fin n => win (num y) (b * i) b
/-- The bytes of a vector, and of a list of vectors. -/
def lenOf (v : pack.Vector) : ℕ := (v.count.val * v.bits.val + 7) / 8
def lenAll (l : List pack.Vector) : ℕ := (l.map lenOf).sum
/-- The bounds under which the code reads a vector. -/
def Sane (v : pack.Vector) : Prop := v.bits.val ≤ 64 ∧ (v.modulus.val ≠ 0 → v.bits.val ≤ 62 ∧ v.modulus.val ≤ 2 ^ v.bits.val) ∧
  v.count.val * v.bits.val + 64 ≤ Usize.max
/-- The bytes have the vector's length, zero bits after the last value, and each value in range. -/
def Held (v : pack.Vector) (y : Bytes) : Prop := y.length = lenOf v ∧ num y < 2 ^ (v.count.val * v.bits.val) ∧
  (v.modulus.val ≠ 0 → ∀ x ∈ taken v.bits.val v.count.val y, x < v.modulus.val)
/-- The bytes are one such piece for each vector. -/
def FitsAll : List pack.Vector → Bytes → Prop
  | [], y => y = []
  | v :: l, y => Held v (y.take (lenOf v)) ∧ FitsAll l (y.drop (lenOf v))
variable {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m)
/-- The least residues of the values. -/
def residues (l : List F) : List ℕ := l.map fun a => (L.val a).val
end Bits
end Refine.Moulin
