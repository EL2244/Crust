import Glaze.Game.Proof.Engine.Fits
import Glaze.Game.Proof.Engine.Room
import Glaze.Game.Proof.Engine.Masks
import Glaze.Game.Proof.Engine.Valued
import Glaze.Game.Proof.Engine.Drawn
import Glaze.Game.Proof.Engine.Values
import Glaze.Game.Proof.Engine.Gives
import Glaze.Game.Proof.Engine.Translate
import Glaze.Game.Proof.Engine.WireTop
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
