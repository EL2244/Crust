import Graupel.Generator.Statement
import Graupel.Statement.Problems
/-! # From blocks to LWE

The protocol uses the generator one block at a time. A block has 60 rows and 256 positions, with eight outputs at each
slot. Output `i` at position `a` is a step map of the trace of an inner product over the field of `769 ^ 2` elements. That
trace is an inner product mod 769 of length 768, and the 60 rows share its public vector. So a block is 2,048 samples
of the generator's game, on 60 rows and two orbits (the two cycles of positions). Telling real blocks from ideal ones is
then at least as hard as decision LWE mod 769 in dimension 767 with noise from the ramp on 16 values, at a loss of 60.

The public values are uniform here. The protocol expands them from a block's identifier by SHAKE128, which its proof
treats as a random oracle. At the cap of `2 ^ 64` blocks, each reduction asks for `2 ^ 75` samples. -/
noncomputable section
namespace Graupel.Generator.Blocks
open Common Classical

instance : Fact (Nat.Prime 769) := ⟨by norm_num⟩

/-! ## The game on blocks -/
/-- Uniform public values, with the block that they give under the seed `K`, or with the maps at uniform residues. -/
def answer (real : Bool) (K : GeneratorSeed) : PMF (Streams × PlainBlock) :=
  (unif Streams).bind fun α =>
    (if real then pure (generate K α) else (unif Residues).map fun φ j t π => stepMaps π (φ j t π)).map (α, ·)
/-- The seed is drawn once, and each call gets a fresh answer. -/
def game (real : Bool) : Game Unit (fun _ : Unit => Streams × PlainBlock) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) (((), ·) <$> sample (unif GeneratorSeed))
    (fun _ K => (·, K) <$> sample (answer real K)) fun b _ => pure b
abbrev Teller := Prog Unit (fun _ => Streams × PlainBlock) Bool
/-- The advantage of `D` in telling real blocks from ideal ones. -/
def advantage (D : Teller) : ℝ := |(game true).chance (fun _ => D) - (game false).chance fun _ => D|

/-! ## The maps as arcs -/
/-- An odd map as 31 arcs from `-384` on: the runs (width, value) in reverse with the opposite sign, the zero cell
`[-16, 16]`, and the runs. -/
def oddArcs (runs : List (ℕ × ℤ))
    (wide : ∀ c : Fin 31, 16 ≤ ((runs.reverse ++ (33, 0) :: runs).getD c 0).1 := by decide)
    (total : ∑ c : Fin 31, ((runs.reverse ++ (33, 0) :: runs).getD c 0).1 = 769 := by decide) : Steps 769 16 ℤ :=
  ⟨-384, 31, fun c => ((runs.reverse ++ (33, 0) :: runs).getD c 0).1,
    fun c => (if c.val < 15 then -1 else 1) * ((runs.reverse ++ (33, 0) :: runs).getD c 0).2, wide, total⟩
/-- The arcs of `step0`. -/
def arcs0 : Steps 769 16 ℤ := oddArcs [(36, 14), (28, 7), (26, 4), (27, 7), (38, 10), (17, 16), (35, 22), (26, 24),
  (26, 26), (21, 31), (19, 27), (17, 32), (19, 32), (17, 40), (16, 137)]
/-- The arcs of `step1`. -/
def arcs1 : Steps 769 16 ℤ := oddArcs [(40, 27), (36, 21), (32, 25), (32, 41), (28, 49), (28, 68), (24, 77), (24, 63),
  (20, 75), (20, 99), (20, 112), (16, 134), (16, 137), (16, 202), (16, 140)]
/-- The arcs of `quarter`. -/
def arcsQuarter : Steps 769 16 ℤ :=
  ⟨-384, 7, ![96, 96, 96, 193, 96, 96, 96], ![3, 2, 1, 0, 1, 2, 3], by decide, by decide⟩
/-- The map of each output. -/
def arcs : Fin 8 → Steps 769 16 ℤ := ![arcs0, arcs0, arcs0, arcs1, arcs1, arcs1, arcsQuarter, arcsQuarter]

/-! ## The reduction -/
/-- The public values that hold the vectors `v i a` of all outputs and positions. Coordinates `256 b + 2 p` and
`256 b + 2 p + 1` of a vector meet the two parts of seed row `b` at place `p` of the cycle. The trace doubles the first part
and multiplies the second by 14, and 385 and 55 are the inverses of 2 and 14. -/
def streamsOf (v : Fin 8 → Fin 256 → Fin 768 → ZMod 769) : Streams := fun i g r x =>
  let w := v i (rotate x (128 - 16 * g))
  (385 * w ⟨256 * (r / 16) + 2 * ((x + r % 16) % 128), by omega⟩,
    55 * w ⟨256 * (r / 16) + 2 * ((x + r % 16) % 128) + 1, by omega⟩)
/-- The values `u i a r` of all outputs, positions and rows, in the layout of a block. -/
def layout {X : Type} (u : Fin 8 → Fin 256 → Fin 60 → X) : Site → Fin 8 → Fin 4 → X × X := fun j t π =>
  (u ⟨2 * π, by omega⟩ (slotPosition j.2 t) j.1, u ⟨2 * π + 1, by omega⟩ (slotPosition j.2 t) j.1)
/-- One block from 2,048 samples: one for each output `i` and position `a`, on the orbit of `a` and with the map of `i`. -/
def block : Prog (Query 769 16 60 2 ℤ) (fun _ => Answer 769 767 60 ℤ) (Streams × PlainBlock) := do
  let y ← each 8 fun i => each 256 fun a => call (⟨a / 128, by omega⟩, fun _ => arcs i)
  pure (streamsOf fun i a => (y i a).1, layout fun i a => (y i a).2)
/-- The reduction to the generator's game runs `D` once and answers each of its calls with one block. -/
def toSamples (D : Teller) : Distinguisher 769 767 16 60 2 ℤ := (D.via fun _ => block).bind fun b => .ret (b = true)
/-- The reduction to LWE for row `h`. -/
def toLwe (h : Fin 60) (D : Teller) : Prog Unit (fun _ => Sample 769 767) Prop := reduction h (toSamples D)

/-- Within the cap on calls, the game on blocks is the problem `generator` of the bound on forgery. Its advantage is the advantage in the
generator's game on samples, and it is at most the sum of 60 advantages against
LWE and the chance that one of the 120 secrets is zero. Each reduction asks for 2,048 samples a block. -/
def Claim : Prop := ∀ D : Teller,
  (Law.Calls (fun _ => true) D (2 ^ 64) → Graupel.advantage Graupel.generator D = advantage D) ∧
  advantage D = |generator (toSamples D)| ∧
  advantage D ≤ ∑ h, |lweRamp 769 767 16 (toLwe h D)| + 120 / 769 ^ 768 ∧
  ∀ m, Law.Calls (fun _ => true) D m →
    Law.Calls (fun _ => true) (toSamples D) (2048 * m) ∧ ∀ h, Law.Calls (fun _ => true) (toLwe h D) (2048 * m)
end Graupel.Generator.Blocks
