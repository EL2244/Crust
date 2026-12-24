import MoulinHelped.Proof.Soundness.All
import MoulinHelped.Witness.PackedCoordinator.ShowReachTwo
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Show

theorem replayedAll : Replayed := replayed Halt.stopFacts Halt.badReads
end MoulinHelped.Packed.CoordinatorWitness.Show
