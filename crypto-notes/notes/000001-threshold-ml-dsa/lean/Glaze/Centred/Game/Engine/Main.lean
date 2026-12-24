import Glaze.Centred.Game.Proof.Engine.Fits
import Glaze.Centred.Game.Proof.Engine.Room
import Glaze.Centred.Game.Proof.Engine.Masks
import Glaze.Centred.Game.Proof.Engine.Valued
import Glaze.Centred.Game.Proof.Engine.Drawn
import Glaze.Centred.Game.Proof.Engine.Values
import Glaze.Centred.Game.Proof.Engine.Gives
import Glaze.Centred.Game.Proof.Engine.Translate
import Glaze.Centred.Game.Proof.Engine.WireTop
-- A copy of `Glaze.Game.Engine.Main` for lists of rows, files and three widths.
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
