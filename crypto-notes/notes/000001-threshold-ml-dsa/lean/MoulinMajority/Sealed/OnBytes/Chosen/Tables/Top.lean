import MoulinMajority.Sealed.OnBytes.Chosen.Tables.Swaps
import MoulinMajority.Sealed.OnBytes.Chosen.Tables.Games
import MoulinMajority.Sealed.OnBytes.Chosen.Tables.Counts
import MoulinMajority.Sealed.OnBytes.Chosen.Tables.Claims
/-! # The step from the game on bytes with key generation to the process -/
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
theorem toProcess : ToProcess := toProcess_of swaps
end MoulinMajority.Sealed.OnBytes.Chosen.Making
