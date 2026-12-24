import Glaze.Game.Proof.Figures.Figured
import Glaze.Game.Proof.Figures.Computed
import Glaze.Game.Proof.Figures.Covered
import Glaze.Game.Proof.Figures.HonestLack
import Glaze.Game.Proof.Figures.FailsClosed
/-! # The four figures, with no part left open -/
namespace Glaze.Game.Qty

theorem figured : Figured := figured_of covered lackMass wrapMass inversion computed fails longRare

end Glaze.Game.Qty
