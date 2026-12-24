import MoulinUnaided.Active.Reshared
import MoulinUnaided.Carries.Proof.Active.Reshared
import MoulinUnaided.Carries.Proof.Active.ResharedNeeded
import MoulinUnaided.Carries.Proof.Tops.Active.Main
/-! # The theorems on a resharing in the game with an active network -/
namespace MoulinUnaided

theorem active_resharesC : Active.Reshared.PassesC := Active.Reshared.passesC engine_forgetsC Common.Channels.named_readers EngineWire.Played.playsC
theorem active_reshare_needsC : Active.Reshared.NeededC := Active.Reshared.neededC
end MoulinUnaided
