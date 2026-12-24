import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Swaps
import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Games
import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Counts
import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.Claims
/-! # The step from the game on bytes to the process -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes
theorem toProcess : ToProcess := toProcess_of swaps
end MoulinMajority.Adaptive.Sealed.OnBytes
