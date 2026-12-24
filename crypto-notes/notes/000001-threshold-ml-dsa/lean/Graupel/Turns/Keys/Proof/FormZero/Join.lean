import Graupel.Turns.Keys.Proof.OnRequest
/-! # After key generation, form 0 by turns: the bounds from the step to Graupel -/
noncomputable section
namespace Graupel.Turns.Keys.FormZero
open Graupel.Tamper.Release (Opens)

theorem unforgeable_of (step : FromGraupel) (counts : Counts) : Unforgeable := fun o k x u y v E F Z C ε qH M room most all few e r => by
  have whole (A) (w : Bounded o A qH M) : forge F Z o C k.test A ≤ limit F Z o C x y (k.error ε) A qH M := by
    obtain ⟨few', a⟩ := step E F Z o C A qH M w
    have b := counts E F Z o C k ε A e r
    have c := forge_le u (room.trans most) all (Nat.lt_succ_of_le few) e r v few'
    unfold limit
    unfold Graupel.bound at c ⊢
    dsimp only at a c ⊢
    linarith
  exact ⟨whole, fun A w => ((relays E F Z o C A).1 _).trans_le (whole _ w.relay)⟩
end Graupel.Turns.Keys.FormZero
