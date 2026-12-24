import MoulinHelped.Sealed.OnBytes.Keys.Tables.Swaps
import MoulinHelped.Sealed.OnBytes.Keys.Tables.Games
import MoulinHelped.Sealed.OnBytes.Keys.Tables.Counts
import MoulinHelped.Sealed.OnBytes.Keys.Tables.Claims
/-! # The step from the game on bytes with key generation to the process -/
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
theorem toProcess : ToProcess := toProcess_of swaps
end MoulinHelped.Sealed.OnBytes.Keys.Making
