import MoulinUnaided.Proof.Active.Played
import MoulinUnaided.Proof.Played.Engine
import MoulinUnaided.Active.Main
/-! # The theorems on the run through the game with an active network -/
namespace MoulinUnaided

theorem active_passes : Active.Played.Passes := Active.Played.passes engine_forgets Common.Channels.named_readers EngineWire.Played.plays
theorem active_meets : Active.Played.Meets := Active.Played.meets
end MoulinUnaided
