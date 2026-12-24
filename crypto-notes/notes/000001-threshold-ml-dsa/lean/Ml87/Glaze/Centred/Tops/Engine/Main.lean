import Ml87.Glaze.Centred.Game.Engine.Main
import Ml87.Glaze.Centred.Game.Witness.Engine
import Ml87.Glaze.Centred.Game.Witness.WireSigns
import Ml87.Glaze.Centred.Proof.Engined.Wired
-- A copy of `Glaze.Centred.Tops.Engine.Main` at the constants of ML-DSA-87.
/-! # Glaze with the centred row at ML-DSA-87: the coins from the lattice engine -/
namespace Ml87.Glaze.Centred
open _root_.Glaze

theorem Engine.layoutFits : _root_.Glaze.Game.OnEngine.Fits := _root_.Glaze.Game.OnEngine.Main.layoutFits
theorem Engine.hasRoom : _root_.Glaze.Game.OnEngine.Room := _root_.Glaze.Game.OnEngine.Main.hasRoom
theorem Engine.redrawValues : _root_.Glaze.Game.OnEngine.Values := _root_.Glaze.Game.OnEngine.Main.redrawValues
theorem Engine.redrawGives : _root_.Glaze.Game.OnEngine.Gives := _root_.Glaze.Game.OnEngine.Main.redrawGives
theorem Engine.translation : _root_.Glaze.Game.OnEngine.Translates := _root_.Glaze.Game.OnEngine.Main.translation
theorem Engine.toIdealCoins : _root_.Glaze.Game.OnEngine.ToCoins := _root_.Glaze.Game.OnEngine.Main.toIdealCoins
theorem Engine.join : _root_.Glaze.Game.OnEngine.Joined := _root_.Glaze.Game.OnEngine.Main.join
theorem Engine.smallTerms : _root_.Glaze.Game.OnEngine.Small := _root_.Glaze.Game.OnEngine.Main.smallTerms
theorem Engine.wireToIdealCoins : _root_.Glaze.Game.OnWire.ToCoins := _root_.Glaze.Game.OnEngine.Main.wireToIdealCoins
theorem Engine.wireJoin : _root_.Glaze.Game.OnWire.Joined := _root_.Glaze.Game.OnEngine.Main.wireJoin
theorem Engine.wireSmallTerms : _root_.Glaze.Game.OnWire.Small := _root_.Glaze.Game.OnEngine.Main.wireSmallTerms
theorem Engine.codes : _root_.Glaze.Game.OnEngine.Witness.Codes := _root_.Glaze.Game.OnEngine.Witness.codes
theorem Engine.reads : _root_.Glaze.Game.OnEngine.Witness.Reads := _root_.Glaze.Game.OnEngine.Witness.reads
theorem Engine.accounts : _root_.Glaze.Game.OnEngine.Witness.Accounts := _root_.Glaze.Game.OnEngine.Witness.accounts
theorem Engine.hands : _root_.Glaze.Game.OnEngine.Witness.Hands := _root_.Glaze.Game.OnEngine.Witness.hands
theorem Engine.signs : _root_.Glaze.Game.OnEngine.Witness.Signs := _root_.Glaze.Game.OnEngine.Witness.signs
theorem Engine.wireSigns : _root_.Glaze.Game.OnWire.Witness.Signs := _root_.Glaze.Game.OnWire.Witness.signs
theorem Engine.wireSignsAll : _root_.Glaze.Game.OnWire.Witness.SignsAll := _root_.Glaze.Game.OnWire.Witness.signsAll
theorem Engine.signsWired : _root_.Glaze.Game.Generated.SignsWired := _root_.Glaze.Game.Generated.signsWired

end Ml87.Glaze.Centred
