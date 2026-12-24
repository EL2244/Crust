import Refine.MoulinSealedBound.Proof.Batch
import Refine.MoulinSealedBound.Proof.Online
import Refine.MoulinSealedBound.Witness.Falls
import Refine.MoulinSealedBound.Witness.Forks
import Refine.MoulinSealedBound.Witness.Met
import Refine.MoulinSealedBound.Witness.Run
import Refine.MoulinSealedBound.Witness.WholeFork
import Refine.MoulinSealedBound.Witness.Wins
import Refine.MoulinSealedBound.Proof.Says
/-! # The witness and the control for the sealed game on the code -/
namespace Refine.MoulinSealedBound.Witness
theorem met : Met := met_of onlinePart batch_holds
theorem signs : SignsOnCode := signs_of onlinePart batch_holds
theorem wins : Wins := MoulinSealedBound.wins
theorem falls : Falls := MoulinSealedBound.falls
theorem roomy : Roomy := MoulinSealedBound.roomy
theorem forks_met : ForksMet := forks_met_of met
theorem replays : ReplayForks := MoulinSealedBound.replays
theorem whole_fork : WholeFork := Fork.whole_of (says_of onlinePart batch_holds) signs
end Refine.MoulinSealedBound.Witness
