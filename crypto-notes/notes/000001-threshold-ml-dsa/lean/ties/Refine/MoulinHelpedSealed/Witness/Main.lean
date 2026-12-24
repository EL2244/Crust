import Refine.MoulinHelpedSealed.Proof.Batch
import Refine.MoulinHelpedSealed.Proof.Online
import Refine.MoulinHelpedSealed.Witness.Falls
import Refine.MoulinHelpedSealed.Witness.Forks
import Refine.MoulinHelpedSealed.Witness.Met
import Refine.MoulinHelpedSealed.Witness.Wins
/-! # The witnesses and controls that need no run -/
namespace Refine.MoulinHelpedSealed.Witness
theorem met : Met := met_of onlinePart batch_holds
theorem wins : Wins := MoulinHelpedSealed.wins
theorem falls : Falls := MoulinHelpedSealed.falls
theorem forks_met : ForksMet := forks_met_of met
theorem count_met : CountMet := MoulinHelpedSealed.count_met
theorem replays : ReplayForks := MoulinHelpedSealed.replays
end Refine.MoulinHelpedSealed.Witness
