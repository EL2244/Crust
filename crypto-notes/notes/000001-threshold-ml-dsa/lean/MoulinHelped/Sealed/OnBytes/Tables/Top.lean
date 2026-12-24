import MoulinHelped.Sealed.OnBytes.Tables.Swaps
import MoulinHelped.Sealed.OnBytes.Tables.Games
import MoulinHelped.Sealed.OnBytes.Tables.Counts
import MoulinHelped.Sealed.OnBytes.Tables.Claims
/-! # The step from the game on bytes to the process -/
namespace MoulinHelped.Sealed.OnBytes
theorem toProcess : ToProcess := toProcess_of swaps
end MoulinHelped.Sealed.OnBytes
