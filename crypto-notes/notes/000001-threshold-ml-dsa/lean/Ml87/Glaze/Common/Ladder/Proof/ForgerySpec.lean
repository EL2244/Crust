import Ml87.Glaze.Common.Hardness
-- A copy of a part of `Common.Ladder.Statement.Forgery` at the constants of ML-DSA-87.
/-! # Two reductions that run a key-only forger

These are steps of the proof of `JointTest.Ends`, and no claim reads them. That claim covers the random oracle world, with `t` shown and 75 hints. -/
noncomputable section
namespace Common
open Classical Finset Function
/-- Two calls of the hash at one input give one answer, whatever runs between them. -/
def World.Consistent (W : World) : Prop := ∀ x (between : Out → W.Prog Unit) s,
  ∀ r ∈ (lawWith W.env.answer (do let o ← W.hash x; between o; pure (o = (← W.hash x))) s).support, r.1
namespace Ladder
/-- The named worlds have a consistent hash, and draw the matrix with no call. -/
def Worlds : Prop := (World.rom.Consistent ∧ World.rom.matrix.Calls (fun _ => true) 0) ∧
  (∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)),
    (World.romWith ν).Consistent ∧ (World.romWith ν).matrix.Calls (fun _ => true) 0) ∧
  ∀ H expandA, (World.plain H expandA).Consistent ∧ (World.plain H expandA).matrix.Calls (fun _ => true) 0
variable (W : World)
/-- A key-only forger gets the seed, the matrix and `t` (or `2^d t₁`), and outputs a message with a signature. -/
abbrev KeyOnly := (Rho × Mat) × Vec 8 Fq → W.Prog (Bytes × Sig)
/-- Runs the forger on the challenge vector as a key, and accepts if it forges. -/
def toMlwe (full : Bool) (ω : ℕ) (B : KeyOnly W) : W.Distinguisher (Vec 8 Fq) := fun a t => do
  let (m, s) ← B (a, shown full t)
  accepts W.hash ω (.of a t) m s
/-- Runs the forger on the target as a key, and reads `μ`, `w₁` and `z` off its forgery. -/
def toStmsis (full : Bool) (B : KeyOnly W) (a : Rho × Mat) (t : Vec 8 Fq) : W.Prog World.Target := do
  let (m, s) ← B (a, shown full t)
  let (mu, w1, _) ← recompute W.hash (.of a t) m s
  pure (mu, w1, s.z)
end Ladder
end Common
