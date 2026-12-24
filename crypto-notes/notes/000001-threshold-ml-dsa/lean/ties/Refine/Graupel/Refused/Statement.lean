import Refine.Graupel.Statement.Unforgeable
import Common.Threshold.Refused.Statement.Deaf
/-! # The crate graupel: the bounds when commands to reshare do not lose the key

On a command to move the key, the caller's step of Statement/Game makes no call of the crate, gives no reply and keeps its
state. Resharing is in the crate graupel-reshare, and games across resharing are outside this file. The common game logs
such a command, and one command beside T - 1 corrupt parties makes the key count as lost. Here the win is read on the log in
which each such command names a void committee (Common/Threshold/Refused/Statement/Deaf). The bounds are those of
Unforgeable, for the adversary behind the swap, which writes the void committee into these commands and passes all moves on.
The counts at a true release and the games on seeds are not restated here.

The swap keeps no state and reads no rule. Nothing is left of the loss by commands: by SwapPlain, a key is protected
exactly if it was born and the model bears the corrupt parties of its committee.
The swap keeps each count of moves (Refused.swap_counts). Each such command still uses its run number and counts among the
M moves. Refused/Release has the bound at a true release, and no other bound of the folder is restated. -/
noncomputable section
namespace Refine.Graupel.Refused
open Common Common.Threshold _root_.Graupel Finset MeasureTheory
variable (D : Deployment)
/-- The stricter chance of a forgery on the crate's calls, when the oracles are the table O. -/
def strictAt (moment : Moment) (C : Finset Party) (A : D.Attacker) (O : Table') : ℝ :=
  let f := D.step (D.X O)
  (D.modelWith f).adv (.fixed O) C (D.goal f moment).voided fun v => (A v).via (D.pass f)
/-- The adversary behind the swap. It does not depend on the table. -/
def swapped (A : D.Attacker) : D.Attacker := (D.schemeWith fun _ _ _ m => ((none, []), m)).swap.run A
/-- On a command to move the key the caller's step gives no reply and keeps its state. -/
def Refuses : Prop := ∀ (D : Deployment) X r h new aux seed m, D.step X r (.inl (.reshare h new aux)) seed m = ((none, []), m)
/-- The win is stricter, at both moments. -/
def Stricter : Prop := ∀ (D : Deployment) moment C A O, D.forgeAt moment C A O ≤ strictAt D moment C A O
/-- The condition holds at each table. The mean of the stricter chance keeps the bound, at both moments. -/
def Unforgeable : Prop := ∀ D : Deployment, (∀ O, (D.modelWith (D.step (D.X O))).Deaf) ∧
  ∀ (moment : Moment) (C : Finset Party) (ε : ℝ) (A : D.Attacker) (qH M : ℕ), #C < D.T → 0 ≤ ε → D.E.Correct ε →
  (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) M) →
  ∃ g : Table' → ℝ, Integrable g tables ∧ (∀ O, strictAt D moment C A O ≤ g O) ∧
    ∫ O, g O ∂tables ≤ boundAt D.F D.T D.N C ε qH M (D.relay (swapped D A)) moment
end Refine.Graupel.Refused
