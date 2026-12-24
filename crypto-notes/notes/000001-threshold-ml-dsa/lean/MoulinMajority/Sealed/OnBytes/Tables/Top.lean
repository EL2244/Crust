import MoulinMajority.Sealed.OnBytes.Tables.Swaps
import MoulinMajority.Sealed.OnBytes.Tables.Games
import MoulinMajority.Sealed.OnBytes.Tables.Counts
import MoulinMajority.Sealed.OnBytes.Tables.Claims
/-! # The step from the game on bytes to the process -/
namespace MoulinMajority.Sealed.OnBytes
theorem toProcess : ToProcess := toProcess_of swaps
end MoulinMajority.Sealed.OnBytes
