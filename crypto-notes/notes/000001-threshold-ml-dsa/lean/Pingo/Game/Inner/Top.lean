import Pingo.Game.Inner.Most
import Pingo.Game.Inner.Attempts

/-! # Pingo: from the true inner game to the simulator -/
namespace Pingo.Game
theorem innerHops : InnerHops := innerHops_of_attempts attempts
end Pingo.Game
