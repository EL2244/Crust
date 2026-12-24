import MoulinMajority.Sealed.Witness.Met
import MoulinMajority.Sealed.Witness.Controls
import MoulinMajority.Sealed.Witness.Signs
import MoulinMajority.Sealed.Witness.Beside
import MoulinMajority.Sealed.Witness.AfterRun
/-! # The witnesses and controls of the sealed layer -/
namespace MoulinMajority.Sealed.Witness.Main
theorem met : Met := Sealed.met
theorem roomy : Roomy := Sealed.roomy
theorem decodes : Decodes := Sealed.decodes
theorem roomyQuantum : RoomyQuantum := Sealed.roomyQuantum
theorem signs : Signs := Seen.signs
theorem signsBesideCopy : SignsBesideCopy := Seen.signs_beside
theorem signsBesideCorrupt : SignsBesideCorrupt := Seen.Wide.signs_corrupt
theorem wins : Wins := Seen.wins
theorem winsAfterRun : WinsAfterRun := Sealed.winsAfterRun
theorem forks : Forks := Sealed.forks
theorem needsSum : NeedsSum := Sealed.needsSum
theorem staysShut : StaysShut := Sealed.staysShut
end MoulinMajority.Sealed.Witness.Main
