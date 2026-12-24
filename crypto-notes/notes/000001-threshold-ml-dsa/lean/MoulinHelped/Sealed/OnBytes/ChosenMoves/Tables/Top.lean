import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Swaps
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Games
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Draws
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Masks
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Veils
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Forgets
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Unique
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Join
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Counts
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Tables.Claims
/-! # The step from the game on bytes with key runs to the process -/
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
theorem toProcess : ToProcess := toProcess_of draws masking veils forgets swaps relayed
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
