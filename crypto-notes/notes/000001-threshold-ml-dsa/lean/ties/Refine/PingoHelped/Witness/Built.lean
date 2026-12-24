import Refine.PingoHelped.Witness.AheadHelper
/-! # Helpers ahead: a holder exists -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Refine.Pingo _root_.Pingo

/-- At a row of five parties a holder exists, whatever the size of words. -/
theorem holder : Nonempty (Ahead.Holder triangle) :=
  Eng.tower.elim fun τ => ⟨⟨signer (Γ := triangle) (.refl (Fin 5)) (0 : Fin 5) (fun _ => .replicate 32 0) true 0, τ,
    Eng.pointsFor τ _ (by decide), fun _ => rfl, ⟨false, 1, 1, 1⟩⟩⟩

end Refine.PingoHelped.Witness
