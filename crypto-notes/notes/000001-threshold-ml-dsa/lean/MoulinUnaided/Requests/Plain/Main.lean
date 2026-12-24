import MoulinUnaided.Requests.Plain.Proof.Game
import MoulinUnaided.Requests.Plain.Proof.Wins
import MoulinUnaided.Requests.Tries.Main
/-! # The theorems on lists and many tries for the win that reads no command to reshare, line or threshold -/
namespace MoulinUnaided.Requests.Tries.Plain.Main

theorem covered : Covered := Plain.covered
theorem figure : Figure := Plain.figure Tries.Main.figure
theorem wins : Wins := Screen.plain_wins
end MoulinUnaided.Requests.Tries.Plain.Main
