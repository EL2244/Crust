import Ml87.Glaze.Centred.Game.Proof.Engine.Fits
import Ml87.Glaze.Centred.Game.Proof.Engine.Room
import Ml87.Glaze.Centred.Game.Proof.Engine.Masks
import Ml87.Glaze.Centred.Game.Proof.Engine.Valued
import Ml87.Glaze.Centred.Game.Proof.Engine.Drawn
import Ml87.Glaze.Centred.Game.Proof.Engine.Values
import Ml87.Glaze.Centred.Game.Proof.Engine.Gives
import Ml87.Glaze.Centred.Game.Proof.Engine.Translate
import Ml87.Glaze.Centred.Game.Proof.Engine.WireTop
-- A copy of `Glaze.Centred.Game.Engine.Main` at the constants of ML-DSA-87.
/-! # Glaze with its coins from the lattice engine: the theorems -/
namespace Glaze.Game.OnEngine.Main

theorem layoutFits : Fits := fits masking reading
theorem hasRoom : Room := room
theorem redrawValues : Values := values placing masking reading valued drawn
theorem redrawGives : Gives := gives redrawValues
theorem translation : Translates := translates redrawGives hasRoom
theorem toIdealCoins : ToCoins := toCoins layoutFits redrawGives translation
theorem join : Joined := joined toIdealCoins
theorem smallTerms : Small := small
theorem wireToIdealCoins : OnWire.ToCoins := OnWire.toCoins layoutFits redrawGives translation
theorem wireJoin : OnWire.Joined := OnWire.joined wireToIdealCoins
theorem wireSmallTerms : OnWire.Small := OnWire.small

end Glaze.Game.OnEngine.Main
