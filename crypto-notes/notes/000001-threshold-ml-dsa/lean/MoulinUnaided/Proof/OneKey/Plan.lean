import MoulinUnaided.Statement.OneKey
/-! # The parts of the proof under one key -/
noncomputable section
namespace MoulinUnaided.OneKey
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Joined

/-- The game over the board is below the game on the engine's network, whatever answers the oracles and the engine's streams. -/
def OnBoard : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) L n (A : Player Q T L n (Forgery τ))
  (E : Env (Ora (Z.setup C R)) (Ora.Ans _)), (board Q T L n).adv E C (logged ((board Q T L n).unanswered 4)).onBoard (simulator 2 (lifted A)) ≤
    E.Pr (EngineWire.wholeGame T.wider (rules n) L (after Q Z C R) (lower A))
def Asking : Prop := Always fun _ _ _ _ T _ _ A _ s m w p =>
  EngineWire.Asks (lower A) m (w + p) ∧ Budget (τ := τ) _ T.suite (lifted A) s (2 ^ 180) 2
end MoulinUnaided.OneKey
