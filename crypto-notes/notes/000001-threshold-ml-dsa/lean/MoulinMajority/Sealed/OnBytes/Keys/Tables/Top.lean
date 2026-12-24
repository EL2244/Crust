import MoulinMajority.Sealed.OnBytes.Keys.Tables.Swaps
import MoulinMajority.Sealed.OnBytes.Keys.Tables.Games
import MoulinMajority.Sealed.OnBytes.Keys.Tables.Counts
import MoulinMajority.Sealed.OnBytes.Keys.Tables.Claims
/-! # The step from the game on bytes with key generation to the process -/
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
theorem toProcess : ToProcess := toProcess_of swaps
end MoulinMajority.Sealed.OnBytes.Keys.Making
