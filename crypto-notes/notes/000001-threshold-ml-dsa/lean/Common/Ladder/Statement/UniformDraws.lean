import Common.Ladder.Statement.Published
import Quantum.Lift.Statement.BallInverse
/-! # The step to the published form of SelfTargetMSIS, with uniform draws in the reduction
The solver `toOne` makes one exact draw that has no program: an answer of the hash that SampleInBall maps to a given challenge.
Here this answer is computed from 256 uniform bytes by `BallInverse.sample`, which undoes the 49 steps of SampleInBall
(`BallInverse.bytes` is the same map on tables). The reduction's own draws are then uniform bytes, beside those of the solver that it runs, and the price is `2^-400` a call.
Running time and the size of the table are not counted. -/
noncomputable section
namespace Common.Ladder
open Classical Function
/-- `merged`, with the computed answer at `c~`. -/
def mergedRun (x : Bytes) (T : Bytes → Option Out) : One (Out × (Bytes → Option Out)) :=
  match T x with
  | some o => pure (o, T)
  | none => do
    let o ← sample (unif Out)
    match parse x with
    | none => pure (o, update T x o)
    | some (mu, w1) =>
      let c ← call (mu, spread w1)
      let o' := BallInverse.sample c (← sample (unif Out))
      pure (o, update (update T (take 48 o) ((T (take 48 o)).getD o')) x o)
/-- `toOne` on this table. -/
def toOneRun (B : Rho × Mat → Vec 6 Fq → P World.Target) (A : Mat) (t : Vec 6 Fq) :
    One (Bytes × Vec 6 Fq × Vec 5 Fq × (Fin 256 → ℤ)) := do
  let rho ← sample (unif Rho)
  let ((mu, w1, z), T) ← (B (rho, A) (-t)).serve mergedRun fun _ => none
  let ((_, c), _) ← (challengeOf call mu w1).serve mergedRun T
  pure (mu, spread w1 - (A.app z + scale c t), z, c)
/-- **The published form, with uniform draws in the reduction.** For a classical solver with at most `n` calls of the hash. The first clause
puts `toOneRun` in place of `toOne` in each bound, as in `StockFromPublished`. -/
def UniformDraws : Prop := ∀ (n : ℕ) (B : Rho × Mat → Vec 6 Fq → P World.Target), (∀ a t, (B a t).Calls (fun _ => true) n) →
  stmsisPublished (toOne B) ≤ stmsisPublished (toOneRun B) + (n + 2) / 2 ^ 400 ∧
  World.rom.stmsis65 B ≤ stmsisPublished (toOneRun B) + oracleLoss n + (n + 2) / 2 ^ 400 ∧
  ∀ A t, (toOneRun B A t).Calls (fun _ => true) (n + 2)
/-- Half-byte `i` of `x` after the first 64 bytes, the low half first. -/
def halfByte (x : Bytes) (i : ℕ) : ℕ := (x.getD (64 + i / 2) 0).val / 16 ^ (i % 2) % 16
/-- `parse` needs no search: it tests the length, takes 64 bytes and reads half-bytes. -/
def ParsePlain : Prop := ∀ x, parse x = if x.length = 832 then some (x.take 64, fun i : Fin (6 * 256) => (halfByte x i : ZMod 16)) else none
end Common.Ladder
