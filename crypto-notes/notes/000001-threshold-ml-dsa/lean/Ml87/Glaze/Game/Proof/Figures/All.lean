import Ml87.Glaze.Game.Proof.Figures.Figured
import Ml87.Glaze.Game.Proof.Figures.Computed
import Ml87.Glaze.Game.Proof.Figures.Covered
import Ml87.Glaze.Game.Proof.Figures.HonestLack
import Ml87.Glaze.Game.Proof.Figures.FailsClosed
-- A copy of `Glaze.Game.Proof.Figures.All` at the constants of ML-DSA-87.
/-! # The four figures, with no part left open -/
namespace Glaze.Game.Qty

theorem figured : Figured := figured_of covered lackMass wrapMass inversion computed fails longRare

end Glaze.Game.Qty
