import ExactSeeds.SlotBatch.Proof.Joined.RunsMore
import ExactSeeds.SlotBatch.Proof.Joined.Long
/-! # The claims on slots with a factor for started names, and with long streams -/
namespace ExactSeeds.SlotBatch

theorem runsReduce : Joined.RunsReduce := Joined.Proof.runsReduce
theorem oneCap : Joined.OneCap := Joined.Proof.oneCap
theorem runsUnforgeable : Joined.RunsUnforgeable := Joined.Proof.runsUnforgeable
theorem wholeRunsReduce : Joined.WholeRunsReduce := Joined.Proof.wholeRunsReduce
theorem runsCalls : Joined.RunsCalls := Joined.Proof.runsCalls
theorem wholeRunsUnforgeable : Joined.WholeRunsUnforgeable := Joined.Proof.wholeRunsUnforgeable
theorem wholeRunsStandard : Joined.WholeRunsStandard := Joined.Proof.wholeRunsStandard
theorem wholeRunsAtDesign : Joined.WholeRunsAtDesign := Joined.Proof.wholeRunsAtDesign_of Joined.Proof.writtenAtDesign
theorem listed : Joined.Listed := Joined.Proof.listed
theorem refusing : Joined.Refusing := Joined.Proof.refusing
theorem cappedReduce : Joined.CappedReduce := Joined.Proof.cappedReduce
theorem runsSolverCalls : Joined.RunsSolverCalls := Joined.Proof.runsSolverCalls
theorem runsDeployed : Joined.RunsDeployed := Joined.Proof.runsDeployed
theorem runsDeployedAtDesign : Joined.RunsDeployedAtDesign := Joined.Proof.runsDeployedAtDesign_of wholeRunsAtDesign
theorem longLabels : Joined.LongLabels := Joined.Proof.longLabels
theorem coverLabels : Joined.CoverLabels := Joined.Proof.coverLabels
theorem wholeLong : Joined.WholeLong := Joined.Proof.wholeLong
theorem wholeCipher : Joined.WholeCipher := Joined.Proof.wholeCipher
end ExactSeeds.SlotBatch
