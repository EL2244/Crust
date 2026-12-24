import Refine.Graupel.Statement.RawGame
import Refine.Graupel.Statement.Release
/-! # The bound at a true release, against an adversary that reads the bytes of the hashes

The game of Statement/Release on the table that Statement/RawGame reads from uniform bytes. The limits are those of both files. -/
noncomputable section
namespace Refine.Graupel.Raw
open Classical Finset Common Common.Hop Common.Threshold _root_.Graupel MeasureTheory
variable {L : ℕ} (D : Deployment)

/-- The chance of a forgery at a true release on the crate's calls, when the bytes are r. -/
def releasedOn (C : Finset Party) (A : Attacker D L) (r : Bytes' L) : ℝ :=
  D.forgeReleasedAt C (fun v => (A v).via (answered fun x => r (.inr x))) (table D.σ r)
/-- The bound of UnforgeableAtRelease holds at the adversary behind plain, with one more term. -/
def UnforgeableAtRelease : Prop := ∀ (D : Deployment) L (C : Finset Party) (ε : ℝ) (A : Attacker D L) (qH M : ℕ),
  2 ^ 25 ≤ L → #C < D.T → 0 ≤ ε → D.E.Correct ε → (∀ v, Law.Calls (hashes D) (A v) qH ∧ Law.Calls (!hashes D ·) (A v) M) →
  let B := D.relay (behind D A)
  ∃ g : Bytes' L → ℝ, Integrable g (drawn L) ∧ (∀ r, releasedOn D C A r ≤ g r) ∧ ∫ r, g r ∂drawn L ≤
    bound (calls qH M) ε (Release.advPrf D.F D.T D.N C B + advCollision D.F D.T D.N C B) (Release.machinery D.F D.T D.N C B)
      (2 ^ (1.21 : ℝ) * Release.advForgery D.F D.T D.N C B) + (qH + 2 ^ 14 * (M + 1) : ℕ) * (1 / 2 ^ 359)
end Refine.Graupel.Raw
