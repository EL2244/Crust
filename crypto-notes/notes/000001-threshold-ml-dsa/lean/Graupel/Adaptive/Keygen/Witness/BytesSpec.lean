import Graupel.Adaptive.Keygen.Statement.Game
/-! # Key generation under adaptive corruption: a tape of the samplers' bytes

The draws of Table 3 of specs/graupel-keygen.md are read from uniform bytes by the table samplers, so a fall may show these bytes. The streams from
which the code expands the bytes are not modelled. -/
noncomputable section
set_option synthInstance.maxSize 2048
namespace Graupel.Adaptive.Keygen.Control
open Classical Finset Function Common
open Graupel.Keygen.Whole (Draw Place Digit Group)
/-- The 16 bytes of one draw from a table, and room for the at most 20 draws of one value. -/
abbrev Sixteen := Fin 16 → Fin 256
abbrev Word := Fin 20 → Sixteen
/-- The value that tableDraw reads from its bytes. -/
def scan (s : ℝ) (K : ℕ) (v : Sixteen) : ℤ :=
  let x := ∑ i, (v i).val * 256 ^ i.val
  let size : ℤ := #{k ∈ Icc 1 K | x / 2 < tableEntry s K 16 k}
  if x % 2 = 1 then -size else size
/-- The sum of the weights of a chain times the draws that the word gives in order. -/
def summed (i : ℕ) (named : List ℕ) (w : Word) : ℤ :=
  ∑ k : Fin 20, ((List.range' 1 i).map chainWeight ++ named).getD k 0 * scan 13.2 155 (w k)
def maskRead (i : Fin 28672) : Word → ℤ := let b := i.val / 512
  if b < 51 then summed 3 [60, 6] else if b < 54 then summed 5 [4218] else if b = 54 then summed 6 [6962] else summed 5 [6747]
def errorRead (g : Group) (w : Word) : ℤ := if g.Seed then summed 2 [22, 8] w else scan (√25.92) 60 (w 0)
/-- One word for each value of Table 3 of specs/graupel-keygen.md. -/
abbrev Words := (Place → Word) × (Fin 128 → Word) × (Fin 28672 → Word) × (Fin 512 → Word) × (Fin 512 → Word) × (Digit → Word) ×
  (Group → Fin 4 → Fin 15360 → Word)
def Words.read (w : Words) : Draw :=
  ⟨fun p => summed 12 [5018819977] (w.1 p), fun k => summed 19 [650 * 2 ^ 43] (w.2.1 k), fun i => maskRead i (w.2.2.1 i),
    fun r => summed 9 [5764803] (w.2.2.2.1 r), fun r => summed 10 [49407927] (w.2.2.2.2.1 r),
    fun d => summed 12 [5018819977] (w.2.2.2.2.2.1 d), fun g a k => errorRead g (w.2.2.2.2.2.2 g a k)⟩
/-- On uniform words the values have the law of the draws. -/
def FromBytes : Prop := ∃ D : Tape, ∃ e : D.Ω ≃ Words, D.law.map e = unif Words ∧ D.read = Words.read ∘ e
end Graupel.Adaptive.Keygen.Control
