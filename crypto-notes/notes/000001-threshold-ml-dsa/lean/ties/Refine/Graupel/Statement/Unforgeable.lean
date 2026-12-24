import Refine.Graupel.Statement.Game
import Graupel.Statement.LastMessage.Claim
/-! # Unforgeability of the crate's calls

The bounds of Graupel.unforgeable and Graupel.unforgeable_at_last_message, for an adversary against parties that run
the crate's calls. The reductions are those of the model, run on the relayed adversary. The hypothesis Correct is on the
evaluator that the engine computes, whose circuit is not translated. As in the model, the count at the
last message does not order a run's replies against its request. An adversary picks the labels of runs, so it loses
nothing by giving each request a new one. -/
noncomputable section
namespace Refine.Graupel
open Common Common.Threshold _root_.Graupel Finset MeasureTheory

/-- The model's bound at each moment, for an adversary B on the model's game. -/
def boundAt {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (qH M : ℕ) (B : Adversary F T N) :
    Moment → ℝ
  | .opened => bound (calls qH M) ε (advPrf F T N C B .opened + advCollision F T N C B)
      (advOpening F T N C B + advCircular F T N C B + advGenerator F T N C B + advLock F T N C B) (advForgery F T N C B)
  | .answered => bound (calls qH M) ε (advPrf F T N C B .answered + advCollision F T N C B)
      (Graupel.LastMessage.machinery F T N C B) (2 ^ (1.21 : ℝ) * Graupel.LastMessage.advForgery F T N C B)
/-- At each table of the oracles the chance of a forgery lies below g, and the mean of g keeps the bound. A message
counts as signed when its honest signers have opened their commitments, or when they have sent their last message. -/
def Unforgeable : Prop := ∀ (D : Deployment) (moment : Moment) (C : Finset Party) (ε : ℝ) (A : D.Attacker) (qH M : ℕ),
  #C < D.T → 0 ≤ ε → D.E.Correct ε →
  (∀ v, (A v).Calls Move.isOracle qH ∧ (A v).Calls (!Move.isOracle ·) M) →
  ∃ g : Table' → ℝ, Integrable g tables ∧ (∀ O, D.forgeAt moment C A O ≤ g O) ∧
    ∫ O, g O ∂tables ≤ boundAt D.F D.T D.N C ε qH M (D.relay A) moment
end Refine.Graupel
