import MoulinHelped.Witness.PackedCoordinator.PairTop
import MoulinHelped.Witness.PackedCoordinator.RunJoin
import MoulinHelped.Witness.PackedCoordinator.ShowAll
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness

theorem named : Named := named_of named_walk
theorem paired : Paired := paired_of Pair.paired_walk
theorem all_of_replayed (h : Replayed) : All := ⟨named, paired, h, Run.loads⟩
theorem all : All := all_of_replayed Show.replayedAll
end MoulinHelped.Packed.CoordinatorWitness
