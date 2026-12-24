import Whiteout.Statement.Game
/-! # SelfTargetMSIS for solvers that draw real numbers

Whiteout's simulator keeps a noisy copy of the key with continuous Gaussian noise, so it is no `Common.Prog`. Here a solver is a
Markov chain on any measurable space. In each step it names the inputs of the challenge hash that it wants, and moves on
their values alone. The relation and its bound are those of `Common.World.stmsis65`. The challenge is `ball (H (μ, w₁))` for a
given function `ball`, whose calls are not counted. When `ball` is SampleInBall on a random table this is ML-DSA-65's problem,
and that step is not in Lean. The library's `sampleInBall` fails `Rule.Valid` on the tables where its 256 bytes run out, so that step must
also replace the output there. Section 6 of proofs/whiteout.md prices this, under (Q + 1) / 2^415 for Q queries. -/
noncomputable section
namespace Whiteout
open Common Classical MeasureTheory ProbabilityTheory
open scoped ENNReal

structure Solver (Y : Type) [MeasurableSpace Y] where
  start : Vec 6 Fq → Measure Y
  prob : ∀ t, IsProbabilityMeasure (start t)
  ask : Y → Set Point
  step : (Point → Seed) → Kernel Y Y
  markov : ∀ g, IsMarkovKernel (step g)
  out : Y → Point × Vec 5 Fq
/-- The values of the challenge hash that are fixed so far. -/
def Table := Point → Option Seed
instance : MeasurableSpace Table := ⊤
/-- Fixes the hash at the points of `U`, by fresh uniform values where it had none. -/
def Table.fill (T : Table) (U : Set Point) : PMF Table :=
  (unif (Point → Seed)).map fun g p => if p ∈ U then some ((T p).getD (g p)) else T p
/-- The values at the points of `U`, and a fixed value elsewhere. -/
def Table.on (T : Table) (U : Set Point) : Point → Seed :=
  fun p => if p ∈ U then (T p).getD (Classical.arbitrary _) else Classical.arbitrary _

variable {Y : Type} [MeasurableSpace Y] (B : Solver Y)
/-- The solver's state and the table after `n` steps on the target `t`. -/
def Solver.run (t : Vec 6 Fq) : ℕ → Measure (Y × Table)
  | 0 => (B.start t).map fun y => (y, fun _ => none)
  | n + 1 => (Solver.run t n).bind fun p => (p.2.fill (B.ask p.1)).toMeasure.bind fun T =>
      (B.step (T.on (B.ask p.1)) p.1).map fun y => (y, T)
/-- `‖z‖∞ ≤ ζ` and `‖2 γ₂ w₁ - (A z - c t)‖∞ ≤ ζ` for `ζ = 724481`. -/
def Solves (A : Mat) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (w1 : Vec 6 (ZMod 16)) (z : Vec 5 Fq) : Prop :=
  size (centred z) ≤ 724481 ∧ size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t))) ≤ 724481
/-- The probability, over a uniform target, that the solver outputs `μ`, `w₁` and `z` that solve the relation for the challenge
`c = SampleInBall(H(μ, w₁))`. -/
def Solver.success (A : Mat) (ball : Seed → Fin 256 → ℤ) (n : ℕ) : ℝ≥0∞ := mean (unif (Vec 6 Fq)) fun t =>
  B.run t n {p | ∃ x, p.2 (B.out p.1).1 = some x ∧ Solves A t (ball x) (B.out p.1).1.2 (B.out p.1).2}
end Whiteout
