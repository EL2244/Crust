import Gyre.Engine.Statement.Scheme
import Common.Threshold.Refused.Statement.Deaf
/-! # Gyre's engine in the common game: the bounds when commands to reshare count for nothing

The engine has no resharing (Gyre's resharing has a game of its own, which this file does not touch), and a step on a command to move a key only looks at the ideal resource. The common game logs
such a command, and T commands, the corrupt parties counted, make the key count as lost. Here the win is read on the log in
which each such command names a void committee (Common/Threshold/Refused/Statement/Deaf). The bounds are those of AtEachHash
and AtRandomHash, for the adversary behind the swap, which writes the void committee into these commands and passes all moves
on.

The swap keeps no state and reads no rule. Nothing is left of the loss by commands: by SwapPlain, a key is protected
exactly if it was born and the model bears the corrupt parties of its committee. -/
noncomputable section
namespace Gyre.Engine.Scheme.Refused
open Common Common.Threshold Gyre.Circuit Classical Finset MeasureTheory Function
variable {p : Setup} (E : Rho → Mat)
/-- The stricter game at level 2, with the caps of capped. -/
def strict (NG N : ℕ) (A : Forger p E) : Prog (Oracle p) (Oracle.Ans p) Prop := (model p E).game p.C (Goal.voided fun f g => do
  pure ((← (model p E).unapproved 2 f g) ∧ g.shared.2.1.born.length ≤ NG ∧ (g.shared.2.1.first.map (·.2.2)).sum ≤ N)) A
/-- The adversary behind the swap. -/
def swapped (A : Forger p E) : Forger p E := (scheme p E).swap.run A
/-- The condition holds, and the swap keeps both counts. -/
def Meets : Prop := ∀ (p : Setup) E, (model p E).Deaf ∧ ∀ (A : Forger p E) qG a, Bounded E A qG a → Bounded E (swapped E A) qG a
/-- The game with caps is stricter, in each environment. SwapPlain has the form with no caps. -/
def Stricter : Prop := ∀ (p : Setup) E NG N (A : Forger p E) (V : Env (Oracle p) (Oracle.Ans p)),
  V.Pr (capped E NG N A) ≤ V.Pr (strict E NG N A)
/-- For every function in place of H, with any caps. -/
def AtEachHash : Prop := ∀ (p : Setup) E H (A : Forger p E) (NG N qG a L : ℕ), p.Ok → Bounded E A qG a → 6 ≤ L →
  chanceAt H (strict E NG N A) ≤ bound E H (swapped E A) NG N qG a L ∧ ∀ g, Online.Starts _ (toOnline E H g N (swapped E A)) N
/-- With H a random oracle. -/
def AtRandomHash : Prop := ∀ (p : Setup) E (A : Forger p E) (qG a L : ℕ), p.Ok → Bounded E A qG a → 6 ≤ L →
  ENNReal.ofReal ((model p E).adv (.random (Oracle.law p)) p.C ((model p E).unapproved 2).voided A) ≤
    letI : MeasurableSpace Out := ⊤
    ∫⁻ H, .ofReal (bound E H (swapped E A) p.procs (p.procs * most p) qG a L) ∂Measure.infinitePi fun _ : Bytes => (unif Out).toMeasure
end Gyre.Engine.Scheme.Refused
