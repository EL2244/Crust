import Pingo.Game.Join
import Pingo.Game.Sized

/-! # Pingo: the forms of the claims, and the join with the engine for any chances -/
namespace Pingo.Game.Contents
open Pingo.Contents

/-- At the chances that count at approval, the forms unfold to the claims of the other files. -/
example : let φ := Pingo.forgery; let ψ : WholeChance := fun _ κ => κ.forgery
  MiddleAt φ = Pingo.Middle ∧ ToKeyOnlyAt φ = Pingo.ToKeyOnly ∧ WithEngineAt φ ψ = Pingo.WithEngine ∧
  WholeToKeyOnlyAt ψ = Pingo.WholeToKeyOnly ∧ SizedAt φ = Pingo.Sized ∧ RampSizedAt ψ = Pingo.RampSized ∧
  StockSizedAt ψ = Pingo.StockSized := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem wholeToKeyOnlyAt_of {φ ψ} (w : WithEngineAt φ ψ) (u : ToKeyOnlyAt φ) : WholeToKeyOnlyAt ψ :=
  fun Γ κ C h some deal pass R Z t α α' A N L hp hκ hR hN h2 h12 h2' h28 hL hZ ht hl htl x hx =>
    (w Γ κ C A N hp.row hp.few hκ hN).trans (add_le_add (u Γ C h some deal pass R Z t α α' _ _ L hp hR
      (Engine.relayCounts Γ κ C A N hN) h2 h12 h2' h28 hL hZ ht hl htl x hx) le_rfl)
end Pingo.Game.Contents
