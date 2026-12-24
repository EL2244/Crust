import MoulinUnaided.Proof.Active.Reshared
import MoulinUnaided.Proof.Active.ResharedNeeded
import MoulinUnaided.Proof.Played.Engine
import MoulinUnaided.Active.Main
/-! # The theorems on a resharing in the game with an active network -/
namespace MoulinUnaided

theorem active_reshares : Active.Reshared.Passes := Active.Reshared.passes engine_forgets Common.Channels.named_readers EngineWire.Played.plays
theorem active_reshare_needs : Active.Reshared.Needed := Active.Reshared.needed
theorem active_reshare_meets : Active.Reshared.Meets := Active.Reshared.meets
end MoulinUnaided
