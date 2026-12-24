import Glaze.Centred.Game.Proof.Figures.Figured
import Glaze.Centred.Game.Proof.Figures.Computed
import Glaze.Centred.Game.Proof.Figures.Covered
import Glaze.Centred.Game.Proof.Figures.HonestLack
import Glaze.Centred.Game.Proof.Figures.FailsClosed
-- A copy of `Glaze.Game.Proof.Figures.All` for lists of rows, files and three widths.
/-! # The four figures, with no part left open -/
namespace Glaze.Game.Qty

theorem figured : Figured := fun _ hR ρ h =>
  chances_of covered lackMass wrapMass inversion fails longRare hR h (by norm_num) ((computed ρ h).mono (by norm_num))
theorem centredFigured : CentredFigured := fun _ hR ρ h c =>
  chances_of covered lackMass wrapMass inversion fails longRare hR h (by norm_num) (computed_centred ρ h c)

end Glaze.Game.Qty
