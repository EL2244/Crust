import Pingo.Game.Wire.Assemble
import Pingo.Game.Wire.Tables

/-! # Pingo: a call of an oracle by the adversary -/
namespace Pingo.Game

theorem keepsOracle : KeepsOracle := keepsOracle_of calls unmoved
end Pingo.Game
