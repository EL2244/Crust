import Glaze.Centred.Game.Proof.Figures.All
import Glaze.Centred.Game.Proof.Figures.Joined
import Glaze.Centred.Game.Proof.Figures.HaarExists
import Glaze.Centred.Pingo.Scores.Proof.Twist.Top
import Glaze.Centred.Game.Main
-- A copy of `Glaze.Game.Figures.Main` for lists of rows, files and three widths.
/-! # Glaze: the figures of the bound, as theorems -/
namespace Glaze.Game

theorem tables : Tables := Qty.tables
theorem derived : Derived := Qty.derived
theorem programmed : Programmed := Qty.programmed
theorem figured : Figured := Qty.figured
theorem centredFigured : CentredFigured := Qty.centredFigured
theorem specNearHaar : SpecNearHaar := Pingo.Scores.Twist.specNearHaar
theorem specFigured : SpecFigured := figured _ specNearHaar
theorem haarExists : HaarExists := Qty.haarExists
theorem stillFails : StillFails := Qty.stillFails
theorem boundAtCaps : Reading := Qty.reading
theorem atSpec : AtSpec := Qty.atSpec_of toKeyOnly specFigured
theorem specCovered : SpecCovered := fun ρ h => ⟨le_rfl, fun C n e c a b d f =>
  ⟨fun _ => 0, fun x => (exactCovers _ _ _ _ _ _ (specFigured ρ h) C n e c a b d f x).trans le_self_add, by simp⟩⟩

end Glaze.Game
