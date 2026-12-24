import Pingo.Game.Inner.Join
import Pingo.Game.Inner.Split
import Pingo.Game.Inner.Salts
import Pingo.Game.Inner.Gates
import Pingo.Game.Inner.Replies
import Pingo.Game.Inner.Turns
import Pingo.Game.Inner.Matrices
import Pingo.Game.Inner.Directions
import Pingo.Game.Inner.Failures
import Pingo.Game.Inner.Locks
import Pingo.Game.Inner.Responses
import Pingo.Game.Inner.Foldings
import Pingo.Game.Inner.Masking
import Pingo.Game.Inner.Scoring
import Pingo.Game.Inner.Nonces

/-! # Pingo: all inner hops but the last -/
namespace Pingo.Game
theorem innerHops_of_attempts (last : Attempts) : InnerHops :=
  innerHops_of split salts gates replies turns matrices directions failures locks responses foldings masking scoring nonces last
end Pingo.Game
