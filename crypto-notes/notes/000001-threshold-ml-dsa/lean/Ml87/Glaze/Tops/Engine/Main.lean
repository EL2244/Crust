import Ml87.Glaze.Game.Engine.Main
import Ml87.Glaze.Game.Witness.Engine
import Ml87.Glaze.Game.Witness.WireSigns
import Ml87.Glaze.Moulin.Statement.Built
/-! # Glaze at ML-DSA-87: the coins from the lattice engine -/
namespace Ml87.Glaze
open _root_.Glaze

theorem Engine.layoutFits : Game.OnEngine.Fits := Game.OnEngine.Main.layoutFits
theorem Engine.hasRoom : Game.OnEngine.Room := Game.OnEngine.Main.hasRoom
theorem Engine.redrawValues : Game.OnEngine.Values := Game.OnEngine.Main.redrawValues
theorem Engine.redrawGives : Game.OnEngine.Gives := Game.OnEngine.Main.redrawGives
theorem Engine.translation : Game.OnEngine.Translates := Game.OnEngine.Main.translation
theorem Engine.toIdealCoins : Game.OnEngine.ToCoins := Game.OnEngine.Main.toIdealCoins
theorem Engine.join : Game.OnEngine.Joined := Game.OnEngine.Main.join
theorem Engine.smallTerms : Game.OnEngine.Small := Game.OnEngine.Main.smallTerms
theorem Engine.wireToIdealCoins : Game.OnWire.ToCoins := Game.OnEngine.Main.wireToIdealCoins
theorem Engine.wireJoin : Game.OnWire.Joined := Game.OnEngine.Main.wireJoin
theorem Engine.wireSmallTerms : Game.OnWire.Small := Game.OnEngine.Main.wireSmallTerms
theorem Engine.samplerLaws : Shared.Games.Engine.Laws := Shared.Games.Engine.laws
theorem Engine.samplersBuilt : Moulin.Engine.SamplersBuilt := ⟨Moulin.Engine.End.pmf_small, Moulin.Engine.End.pmf_wide,
  fun H l => (Moulin.Engine.lawM_eq H _).trans (Moulin.Engine.lawOf_built _ l), by decide +kernel⟩
theorem Engine.reads : Game.OnEngine.Witness.Reads := Game.OnEngine.Witness.reads
theorem Engine.accounts : Game.OnEngine.Witness.Accounts := Game.OnEngine.Witness.accounts
theorem Engine.hands : Game.OnEngine.Witness.Hands := Game.OnEngine.Witness.hands
theorem Engine.signs : Game.OnEngine.Witness.Signs := Game.OnEngine.Witness.signs
theorem Engine.wireSigns : Game.OnWire.Witness.Signs := Game.OnWire.Witness.signs
theorem Engine.wireSignsAll : Game.OnWire.Witness.SignsAll := Game.OnWire.Witness.signsAll

end Ml87.Glaze
