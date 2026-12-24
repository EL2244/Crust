import JointTest.Statement.Core
import Common.Ladder.Statement.OnSupport
/-! # The end at the published form of SelfTargetMSIS

The bounds on Glaze name SelfTargetMSIS with two calls of the hash, for a solver `solving known B` that runs a key-only forger `B` once. This file joins such a solver to
the published form with one oracle (`Common/Ladder/Statement/OnSupport`, whose limits hold here: classical solvers, one exact draw with no program, and no count of time or of the table).
The price `(n + 2)² / 2³⁸⁴ + (n + 3) / 2⁴⁰⁰` is read from a count of the forger's calls. It is near `2⁻¹²⁸` at `2¹²⁸` calls and reaches 1 at `2¹⁹²`. It is added to the advantage,
so a factor or a power that a bound puts on this advantage applies to the price too. -/
noncomputable section
namespace JointTest
open Common Common.KeyOnly Common.Ladder

/-- The solver with two calls is bounded by the solver that `toOne` makes of it, which calls its oracle at most `n + 5` times. Three calls of the hash read `μ` and `w₁` off the forgery. -/
def Joins {K : Type} (B : K → Public → P (Bytes × Sig)) (n : ℕ) : Prop := ∀ known : PMF K,
  World.rom.stmsis65 (solving known B) ≤ stmsisPublished (toOne (solving known B)) + oracleLoss (n + 3) ∧
  ∀ A t, Law.Calls (fun _ => true) (toOne (solving known B) A t) (n + 5)
/-- **The published form.** The step holds for each forger with at most `n` calls of the hash, and so for the forger of `Forges` at the count of `ForgerCalls`. -/
def EndsPublished : Prop :=
  (∀ (K : Type) (B : K → Public → P (Bytes × Sig)) (n : ℕ), (∀ κ k, Law.Calls (fun _ => true) (B κ k) n) → Joins B n) ∧
  ∀ (T : Test) (N : Test.Counts) (A : T.Player (Bytes × Sig)) (q m : ℕ), A.Calls q m → Joins (T.forger N A) (q + (64 * (N.L + 1) + 2) * N.a)
end JointTest
