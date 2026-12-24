import Graupel.Statement.Plain
import Moulin.Statement.Field
/-! # Graupel's reductions: the pick of offsets

The reductions rank the 8,192 public offsets of w by the functions `score`, `least` and `points`. These take a row of
parameters, of which they read the margin `near` alone. The reductions use the row of `Class.c32`, whose margin is
122. At that margin the three functions are `score`, `bestOffset` and `rankedPoints` of `Graupel.Statement.Plain`. The
other entries of a row, with `pack`, `unpack` and `digits`, belong to Moulin's signing layer, whose lemmas on the pick are
reused, and no step of a reduction reads them. -/
open Common Moulin
noncomputable section
namespace Graupel.Proof.Signer
open Classical Finset
open Graupel (Key)

/-- Two sets of parameters of Moulin's variant with a lopsided key, where `wlo` of `c128` is one less than in Table 4 of specs/moulin-signing.md. The reductions read `c32` alone. -/
inductive Class | c32 | c128
/-- A row of parameters. The pick of offsets reads the margin `near` alone, in steps of q / 2 ^ 14. -/
structure Row where (sc1 sc2 lift1 lift2 cap0 cap1 wlo whi near : ℕ) (d1 d2 : ℕ × ℕ)
/-- The two rows. Both have the margin 122. -/
def Class.row : Class → Row
  | c32 => ⟨4, 20, 245760, 49152, 205062, 2441406250, 1101273326709, 11154463868027, 122,
      (20, 715 * 2 ^ 44), (19, 925 * 2 ^ 41)⟩
  | c128 => ⟨5, 30, 196608, 32768, 250040, 3600000000, 1516013002905, 10380283139127, 122,
      (20, 508 * 2 ^ 44), (19, 830 * 2 ^ 41)⟩
variable (r : Row)

/-- Packs two values of 14 bits into one field element, the second times 2 ^ 21. -/
def pack (v : Rounded) (i : Fin 768) : Fp := (v ⟨2 * i, by omega⟩).val + 2 ^ 21 * (v ⟨2 * i + 1, by omega⟩).val
/-- Reads two values modulo 2 ^ 14 from each field element, the second after a division by 2 ^ 21. -/
def unpack (W : Fin 768 → Fp) : Rounded := fun k =>
  let x := (W ⟨k / 2, by omega⟩).val; (if k.val % 2 = 0 then x else x / 2 ^ 21 : ℕ)
/-- Rounds `w` to 14 bits, adds `aw` in packed form, unpacks the sum and adds `sh`. -/
def digits (w : Vec 6 Fq) (aw : Fin 768 → Fp) (sh : Rounded) : Rounded := unpack (pack (roundTo 14 w) + aw) + sh

/-- The score grows with each coefficient that lies within the margin `near` of a boundary between two values of the high
bits w₁. -/
def score (p : Rounded) : ℤ := ∑ i, max 0 ((r.near : ℤ) - 512 + |(((p i).val + 512) % 1024 : ℕ) - (512 : ℤ)|) ^ 2
/-- The 16 offsets of least score among 8,192, in rising order of the score and then of the offset's number. It sorts all
8,192 offsets. -/
def least (A : Mat) (wt : Rounded) (j : Fin 16) : Fin 8192 :=
  let f k := score r (offsetPoint A wt k)
  ((List.finRange 8192).mergeSort fun k k' => f k < f k' ∨ f k = f k' ∧ k ≤ k').getD j 0
/-- The inputs μ ‖ w1Encode(w₁) of the hash H at the 16 best offsets of the rounded vector `wt`. -/
def points (A : Mat) (mu : Bytes) (wt : Rounded) (j : Fin 16) : Bytes :=
  mu ++ w1Encode (roundedHigh (offsetPoint A wt (least r A wt j)))
end Graupel.Proof.Signer
