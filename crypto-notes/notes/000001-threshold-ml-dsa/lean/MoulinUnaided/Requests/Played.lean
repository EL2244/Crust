import MoulinUnaided.Requests.Proof.Path.Top
import MoulinUnaided.Proof.Played.Engine
import MoulinUnaided.Active.Main
/-! # The theorems on the run through the game with lists -/
namespace MoulinUnaided.Requests.Main

theorem passes : Played.Passes := Played.passes engine_forgets Common.Channels.named_readers EngineWire.Played.plays
theorem meets : Played.Meets := Played.meets
theorem refuses : Played.Refuses := Played.refuses
end MoulinUnaided.Requests.Main
