import MoulinUnaided.Active.Played
import MoulinUnaided.Carries.Proof.Active.Played
import MoulinUnaided.Carries.Proof.Played.Engine
import MoulinUnaided.Carries.Proof.Tops.Active.Main
/-! # The theorems on the run through the game with an active network -/
namespace MoulinUnaided

theorem active_passesC : Active.Played.PassesC := Active.Played.passesC engine_forgetsC Common.Channels.named_readers EngineWire.Played.playsC
theorem active_meetsC : Active.Played.MeetsC := Active.Played.meetsC
end MoulinUnaided
