import Glaze.Centred.Game.Proof.Figures.Fails
import Glaze.Centred.Game.Proof.Figures.Rounding
import Glaze.Centred.Game.Proof.Figures.SphereTails
import Glaze.Centred.Game.Proof.Figures.NormRare
import Glaze.Centred.Game.Proof.Figures.Tables
-- A copy of `Glaze.Game.Proof.Figures.FailsClosed` for lists of rows, files and three widths.
/-! # Honest failure, with no premise left -/
namespace Glaze.Game.Qty

theorem fails : Fails := fails_of roundingMgf sphereMgf longRare normRare tables

end Glaze.Game.Qty
