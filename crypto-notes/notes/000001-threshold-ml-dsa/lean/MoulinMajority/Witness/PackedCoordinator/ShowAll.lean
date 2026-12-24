import MoulinMajority.Proof.Soundness.All
import MoulinMajority.Witness.PackedCoordinator.ShowReachTwo
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Show

theorem replayedAll : Replayed := replayed Halt.stopFacts Halt.badReads
end MoulinMajority.Packed.CoordinatorWitness.Show
