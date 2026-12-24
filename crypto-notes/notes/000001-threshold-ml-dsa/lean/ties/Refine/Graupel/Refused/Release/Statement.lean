import Refine.Graupel.Statement.Release
import Refine.Graupel.Refused.Statement
/-! # The crate graupel at a true release, when commands to move the key do not lose it

On a command to move the key the caller's hand-written step makes no call of the crate, gives no reply and keeps its state
(Refused.Refuses). Games across resharing are outside. The game logs the command, so that such commands can make the key
count as lost once the parties asked and the corrupt ones reach T. Here the goal at a true release is read on the log in
which each such command names a void holding, where a key is protected exactly if it was born and fewer than T of its
parties are corrupt (SwapPlain). The bound is that of UnforgeableAtRelease, at the adversary behind the swap, which keeps
no state and each count of moves (Refused.swap_counts). Each such command still uses its run number and counts among the M moves. The forms with standard problems, with
seeds and on the crate's own PRF are not restated, and no witness in this folder plays the loss. -/
noncomputable section
namespace Refine.Graupel.Refused.Release
open Common Common.Threshold _root_.Graupel Finset MeasureTheory
variable (D : Deployment)
/-- Deployment.forgeReleasedAt, with the goal read on the voided log. -/
def strictAt (C : Finset Party) (A : D.Attacker) (O : Table') : ℝ := let f := D.step (D.X O)
  (Env.fixed O).Pr do
    let d ← deal D.F D.T D.N
    let r ← D.recorded f C A d
    ((D.modelWith f).forged 4 fun w x => ∀ y z, (D.modelWith f).New w (D.Released f d.2 r.2.2 w y z) true 4 x).voided r.1 r.2.1
/-- At each table the stricter chance is the chance behind the swap, and at least the chance in the game as it stands. -/
def Carries : Prop := ∀ (D : Deployment) C A O,
  strictAt D C A O = D.forgeReleasedAt C (swapped D A) O ∧ D.forgeReleasedAt C A O ≤ strictAt D C A O
/-- The bound of Refine.Graupel.Main.unforgeable_at_release. -/
def Unforgeable : Prop := ∀ (D : Deployment) (C : Finset Party) (ε : ℝ) (A : D.Attacker) (qH M : ℕ),
  #C < D.T → 0 ≤ ε → D.E.Correct ε → (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) M) →
  let B := D.relay (swapped D A)
  ∃ g : Table' → ℝ, Integrable g tables ∧ (∀ O, strictAt D C A O ≤ g O) ∧ ∫ O, g O ∂tables ≤
    bound (calls qH M) ε (Release.advPrf D.F D.T D.N C B + advCollision D.F D.T D.N C B) (Release.machinery D.F D.T D.N C B)
      (2 ^ (1.21 : ℝ) * Release.advForgery D.F D.T D.N C B)
end Refine.Graupel.Refused.Release
