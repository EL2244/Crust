import Graupel.Statement.LastMessage.Reductions
import Graupel.Statement.Quantum
open Graupel.LastMessage
/-! # Graupel: unforgeability counted at the last message

A message counts as signed only once all honest signers of one request have sent their last message on the same inputs,
for at least one attempt (the moment answered in Game). So a forgery counts even if honest parties approved the message,
opened their commitments to w and sent some last messages.

Once all have, the message counts as signed, although no signature need have come out. The attempt may have been
rejected, as about half of honest attempts are, and the coordinator may have reported a false value to all signers. The
specification calls a message released at a later moment, once the last round has run with the true value (v' = v) on an
accepted attempt (b = 1). The claims in Release.Claim count at that moment.

The bound has the form of that in Unforgeable, over other reductions, which drop forgeries on finished messages. The
factor 2 ^ 1.21 on key-only forgery bounds 1 / (1 - 0.5676), the price of attempts that the forger rejects in advance
(see Spare). The dealer, the oracle model, static corruption of fewer than T parties, the model of the parties'
builds, the caps of 2 ^ 64 blocks and 2 ^ 60 attempts, the premise E.Correct ε and the floor ε + 2 ^ (-136.6) are those of
Claim. An evaluator that passes no block meets the premise, so no rate of signing follows. Corollaries puts standard
problems in place of two terms, and Witness.LossSpec has the figures. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold

/-- Against a classical adversary in the random oracle model. -/
def UnforgeableAtLastMessage : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : Adversary F T N) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M →
  forge F T N .answered C A ≤ bound (calls qH M) ε (advPrf F T N C A .answered + advCollision F T N C A)
    (machinery F T N C A) (2 ^ (1.21 : ℝ) * LastMessage.advForgery F T N C A)
/-- In the quantum random oracle model. The terms are those of the adversary's classical shadow. -/
def QuantumUnforgeableAtLastMessage : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumAdversary F T N) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) → let A : Adversary F T N := B.shadow
  forge F T N .answered C A ≤ quantumBound (d * q + calls (q + h) M) ε (advPrf F T N C A .answered + advCollision F T N C A)
    (machinery F T N C A) (2 ^ (1.21 : ℝ) * LastMessage.advForgery F T N C A)
end Graupel
