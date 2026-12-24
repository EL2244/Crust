import Glaze.Game.Proof.Engine.Fits
import Glaze.Game.Quantum.At228.Statement.Engine
import Glaze.Game.Proof.Engine.Room
import Glaze.Game.Proof.Engine.Masks
import Glaze.Game.Proof.Engine.Valued
import Glaze.Game.Proof.Engine.Drawn
import Glaze.Game.Proof.Engine.Values
import Glaze.Game.Proof.Engine.Gives
import Glaze.Game.Proof.Engine.Translate
import Glaze.Game.Quantum.At228.Proof.Engine.WireTop
import Glaze.Game.Engine.Main
/-! # Glaze with its coins from the lattice engine: the theorems -/
namespace Glaze.Game.At228.OnEngine.Main
export Glaze.Game.OnEngine.Main (toIdealCoins wireToIdealCoins)
end Glaze.Game.At228.OnEngine.Main
namespace Glaze.Game.At228.OnEngine.Main

theorem join : Joined := joined toIdealCoins
theorem wireJoin : OnWire.Joined := OnWire.joined wireToIdealCoins

end Glaze.Game.At228.OnEngine.Main
