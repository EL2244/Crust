import Glaze.Game.Proof.Figures.Fails
import Glaze.Game.Proof.Figures.Rounding
import Glaze.Game.Proof.Figures.SphereTails
import Glaze.Game.Proof.Figures.NormRare
import Glaze.Game.Proof.Figures.Tables
/-! # Honest failure, with no premise left -/
namespace Glaze.Game.Qty

theorem fails : Fails := fails_of roundingMgf sphereMgf longRare normRare tables

end Glaze.Game.Qty
