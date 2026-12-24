import MoulinUnaided.Refused.Plain.Proof
import MoulinUnaided.Refused.Plain.Counts
import MoulinUnaided.Active.Played
/-! # The theorems on the level of the game on real messages -/
namespace MoulinUnaided.Plain.Main

theorem covered : Covered := Plain.covered
theorem split : Split := Plain.split engine_forgets Common.Channels.named_readers EngineWire.Played.plays
theorem within : Within := Plain.within
end MoulinUnaided.Plain.Main
