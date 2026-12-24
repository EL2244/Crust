import MoulinMajority.Sealed.Adaptive.Moves.Tables.Swaps
import MoulinMajority.Sealed.Adaptive.Moves.Tables.Games
import MoulinMajority.Sealed.Adaptive.Moves.Tables.Join
import MoulinMajority.Sealed.Adaptive.Moves.Tables.Counts
import MoulinMajority.Sealed.Adaptive.Moves.Tables.Claims
/-! # The step from the game on bytes with key runs and falls to the process -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
theorem toProcess : ToProcess := toProcess_of draws swaps relayed
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
