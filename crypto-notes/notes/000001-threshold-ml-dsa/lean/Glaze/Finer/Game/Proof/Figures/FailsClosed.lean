import Glaze.Finer.Game.Proof.Figures.Fails
import Glaze.Finer.Game.Proof.Figures.Rounding
import Glaze.Finer.Game.Proof.Figures.SphereTails
import Glaze.Finer.Game.Proof.Figures.NormRare
import Glaze.Finer.Game.Proof.Figures.Tables
-- A copy of `Glaze.Game.Proof.Figures.FailsClosed` for cells of 11 bits and more signers.
/-! # Honest failure, with no premise left -/
namespace Glaze.Game.Qty

theorem fails : Fails := fails_of roundingMgf sphereMgf longRare normRare tables

end Glaze.Game.Qty
