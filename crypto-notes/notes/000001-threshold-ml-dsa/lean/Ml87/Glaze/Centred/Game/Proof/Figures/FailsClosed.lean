import Ml87.Glaze.Centred.Game.Proof.Figures.Fails
import Ml87.Glaze.Centred.Game.Proof.Figures.Rounding
import Ml87.Glaze.Centred.Game.Proof.Figures.SphereTails
import Ml87.Glaze.Centred.Game.Proof.Figures.NormRare
import Ml87.Glaze.Centred.Game.Proof.Figures.Tables
-- A copy of `Glaze.Centred.Game.Proof.Figures.FailsClosed` at the constants of ML-DSA-87.
/-! # Honest failure, with no premise left -/
namespace Glaze.Game.Qty

theorem fails : Fails := fails_of roundingMgf sphereMgf longRare normRare tables

end Glaze.Game.Qty
