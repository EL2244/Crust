import Glaze.Finer.Game.Proof.Figures.Figured
import Glaze.Finer.Game.Proof.Figures.Computed
import Glaze.Finer.Game.Proof.Figures.Covered
import Glaze.Finer.Game.Proof.Figures.HonestLack
import Glaze.Finer.Game.Proof.Figures.FailsClosed
-- A copy of `Glaze.Game.Proof.Figures.All` for cells of 11 bits and more signers.
/-! # The four figures, with no part left open -/
namespace Glaze.Game.Qty

theorem figured : Figured := figured_of covered lackMass wrapMass inversion computed fails longRare

end Glaze.Game.Qty
