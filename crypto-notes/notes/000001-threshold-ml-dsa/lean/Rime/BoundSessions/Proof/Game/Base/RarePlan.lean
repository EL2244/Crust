import Rime.BoundSessions.Proof.Game.Base.Spec
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (calls width)
end Rime.BoundSessions.Keygen
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen
variable {G : Setting} {T : Signer G}
def Zero : (z : Ora T) → z.Ans → Prop
  | .h (.pad _), r => ∃ k, k.val = 0 ∧ r k = 0
  | .h (.dealDraw _ (.opening _)), r => r = 0
  | .h (.image ..), r => ∃ k, r.2 k = 0
  | .h (.box ..), r => 0 < G.width ∧ ∀ k, k.val < 32 → r k = 0
  | _, _ => False
structure Face.Marks (Φ : Face T) (watch : Φ.Z → Bool) (rare : (z : Φ.Z) → Set (Φ.V z)) : Prop where
  mass : ∀ z, watch z → (Φ.ν z).toOuterMeasure (rare z) ≤ .ofReal (1 / 2 ^ 256)
  count : ∀ z, Law.Calls watch (Φ.text z) 1
  link : ∀ z, (∀ r, ¬ Zero z r) ∨
    ∃ (y : Φ.Z) (m : Φ.V y → z.Ans), Φ.text z = .ask y (fun r => .ret (m r)) ∧ watch y ∧ ∀ r, Zero z (m r) → r ∈ rare y
end Rime.BoundSessions.Model
