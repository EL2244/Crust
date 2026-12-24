import ExactSeeds.Robust.Proof.ProgressJoin
import ExactSeeds.Robust.Proof.ProgressCaps
import ExactSeeds.Robust.Proof.ProgressCounts
import ExactSeeds.Robust.Proof.Top
/-! Progress beside cheaters. -/
namespace ExactSeeds.Robust.Proof

theorem progress : Robust.Progress :=
  Progress.progress_of (hopAccounts_of RobustTools.Proof.accounts) (hopBox_of RobustTools.Proof.words RobustTools.Proof.tallies) steps
theorem struck : Struck := struck_of progress
theorem refusalsRare : Refusals :=
  Progress.refusals_of (hopAccounts_of RobustTools.Proof.accounts) (hopBox_of RobustTools.Proof.words RobustTools.Proof.tallies) steps
end ExactSeeds.Robust.Proof
