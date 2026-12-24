import MoulinUnaided.Refused.Plain.Moved.Proof.Game
import MoulinUnaided.Refused.Plain.Moved.Proof.Wins
import MoulinUnaided.Active.Played
/-! # The theorems for the win that reads no command, line or threshold -/
namespace MoulinUnaided.Plain.Moved.Main

theorem covered : Covered := Moved.covered
theorem figure : Figure := Moved.figure
theorem wins : Wins := Moved.wins engine_forgets Common.Channels.named_readers EngineWire.Played.plays
end MoulinUnaided.Plain.Moved.Main
