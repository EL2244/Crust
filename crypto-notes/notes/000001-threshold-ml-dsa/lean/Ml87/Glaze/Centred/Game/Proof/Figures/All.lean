import Ml87.Glaze.Centred.Game.Proof.Figures.Figured
import Ml87.Glaze.Centred.Game.Proof.Figures.Computed
import Ml87.Glaze.Centred.Game.Proof.Figures.Covered
import Ml87.Glaze.Centred.Game.Proof.Figures.HonestLack
import Ml87.Glaze.Centred.Game.Proof.Figures.FailsClosed
-- A copy of `Glaze.Centred.Game.Proof.Figures.All` at the constants of ML-DSA-87.
/-! # The four figures, with no part left open -/
namespace Glaze.Game.Qty

theorem figured : Figured := fun _ hR ρ h =>
  chances_of covered lackMass wrapMass inversion fails longRare hR h (by norm_num) ((computed ρ h).mono (by norm_num))

end Glaze.Game.Qty
