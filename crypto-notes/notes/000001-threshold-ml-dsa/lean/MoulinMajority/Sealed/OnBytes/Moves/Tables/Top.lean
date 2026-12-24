import MoulinMajority.Sealed.OnBytes.Moves.Tables.Swaps
import MoulinMajority.Sealed.OnBytes.Moves.Tables.Games
import MoulinMajority.Sealed.OnBytes.Moves.Tables.Draws
import MoulinMajority.Sealed.OnBytes.Moves.Tables.Veils
import MoulinMajority.Sealed.OnBytes.Moves.Tables.Forgets
import MoulinMajority.Sealed.OnBytes.Moves.Tables.Join
import MoulinMajority.Sealed.OnBytes.Moves.Tables.Counts
import MoulinMajority.Sealed.OnBytes.Moves.Tables.Claims
/-! # The step from the game on bytes with key runs to the process -/
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
theorem toProcess : ToProcess := toProcess_of draws veils forgets swaps relayed
end MoulinMajority.Sealed.OnBytes.Moves.Making
