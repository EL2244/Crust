import Refine.Aggregate.Statement.Oracle

/-! # A hash with structured inputs on SHA-512

A model calls a hash on inputs with a structure, and reads words of its values. The code writes each input out as bytes
and calls SHA-512, once for each block of eight words that it reads. -/

noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Classical Aggregate.Iop Refine.Aggregate
open Aggregate.Iop.Entries (Bytes)

/-- The bytes that give block j of the value at an input, and how many words of the value come from SHA-512. -/
structure Framing (In : Type) where
  frame : In → ℕ → Bytes
  width : In → ℕ
/-- A value with w words, and zero after them. -/
def padded {w : ℕ} (v : Fin w → Word) (i : ℕ) : Word := if h : i < w then v ⟨i, h⟩ else 0

namespace Framing
variable {In : Type} (Φ : Framing In)
/-- The words that h gives at an input. -/
def read (h : Sha) (c : In) (w : ℕ) : Word := wordAt (h (slice (Φ.frame c (w / 8)))) (w % 8)
/-- H gives the words that h gives on the frames. -/
def Frames (h : Sha) (H : In → ℕ → Word) : Prop := ∀ c, ∀ w < Φ.width c, H c w = Φ.read h c w
/-- The input and the block that the bytes x frame, if any. -/
def source (x : Slice U8) : Option (In × ℕ) :=
  if h : ∃ z : In × ℕ, 8 * z.2 < Φ.width z.1 ∧ slice (Φ.frame z.1 z.2) = x then some h.choose else none
/-- Block z.2 of the value v, with the bytes of d past the width. -/
def block (z : In × ℕ) (v : ℕ → Word) (d : Block) : Block :=
  .from (List.ofFn fun k : Fin 64 => if 8 * z.2 + k / 8 < Φ.width z.1
    then ⟨.ofNat _ ((v (8 * z.2 + k / 8)).val / 256 ^ (k.val % 8))⟩ else d.val[k.val]!) List.length_ofFn
/-- The function that answers from H on frames, and from r elsewhere. -/
def patch (H : In → ℕ → Word) (r : Sha) : Sha := fun x => (Φ.source x).elim (r x) fun z => Φ.block z (H z.1) (r x)
/-- Frames are one to one, so each H is framed by some function. -/
def Apart : Prop :=
  (∀ z z' : In × ℕ, 8 * z.2 < Φ.width z.1 → 8 * z'.2 < Φ.width z'.1 →
    slice (Φ.frame z.1 z.2) = slice (Φ.frame z'.1 z'.2) → z = z') ∧ ∀ H r, Φ.Frames (Φ.patch H r) H
/-- The same frames, with the streams of pairs beside them. An address has eight bytes, and a stream 5,474 words. -/
def withStreams : Framing (In ⊕ (Fin 8 → Fin 256)) where
  frame
    | .inl c, j => Φ.frame c j
    | .inr α, j => begun "aggregate/flat-pair" 0 ++ le 4 j ++ le 4 1 ++ List.ofFn α
  width := Sum.elim Φ.width fun _ => 5474
end Framing

/-- The values of a hash G and of a table T of streams, as one function. -/
def both {In A : Type} {w w' : ℕ} (G : In → Fin w → Word) (T : A → Fin w' → Word) : In ⊕ A → ℕ → Word :=
  Sum.elim (fun c => padded (G c)) fun α => padded (T α)

end Refine.Flat
