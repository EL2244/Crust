import Refine.Glaze.Proof.Game.Top
import Refine.Glaze.Proof.Game.Besides
import Refine.Glaze.Proof.Game.Parts
/-! # The signer follows the party of the game -/
namespace Refine.Glaze.Play
theorem follows : Steps ∧ Whole ∧ Besides := ⟨steps, whole, besides⟩
theorem parts : SameRows ∧ Tables ∧ SameSteer ∧ SameCells := ⟨sameRows, tables, sameSteer, sameCells⟩
end Refine.Glaze.Play
