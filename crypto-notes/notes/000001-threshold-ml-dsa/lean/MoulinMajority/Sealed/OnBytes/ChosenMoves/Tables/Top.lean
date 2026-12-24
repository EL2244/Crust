import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Swaps
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Games
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Draws
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Masks
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Veils
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Forgets
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Unique
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Join
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Counts
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Tables.Claims
/-! # The step from the game on bytes with key runs to the process -/
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
theorem toProcess : ToProcess := toProcess_of draws masking veils forgets swaps relayed
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
