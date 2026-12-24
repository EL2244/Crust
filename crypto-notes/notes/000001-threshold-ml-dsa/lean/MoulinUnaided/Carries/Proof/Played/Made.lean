import MoulinUnaided.Carries.Witness.WholePlay
import MoulinUnaided.Proof.Played.Made
/-! # The open game reaches a goal under made keys: the predicate `ReachesC` -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Played
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played Prog
open EngineWire.Played (nonces)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (table mem_unif)

variable {T : Tools G₃} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
/-- On any streams, the open game has a path to the goal that reads under these two keys alone. -/
def ReachesC (ω : Middle.Table) (win : Goal (WiredC T) α) (p : MovesC T α) : Prop := ∀ g fl, ∃ old, T.name old = (made, nonces made 0) ∧
  ∀ (ok : EngineWire.Handle G₃ → Prop) (ok' : T.suite.Handle → Prop), ok first → ok (stored old) →
    (∀ k, keyFor T k = .inl first ∨ keyFor T k = .inl (stored old) → ok' k) →
    Walk (rel ⟨ω, g, ok, fl, ok'⟩) ((modelC T).game {2} win fun w => (liftedC (fun _ => p) w).via (carry (τ := τ))) () True ()
end MoulinUnaided.OneKey.Played
