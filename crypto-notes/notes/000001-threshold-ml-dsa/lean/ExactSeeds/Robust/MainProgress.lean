import ExactSeeds.Robust.Proof.Progress
/-! # The claims on progress beside cheaters, over ideal batches -/
namespace ExactSeeds.Robust

theorem progress : Progress := Proof.progress
theorem struck : Struck := Proof.struck
theorem refusals : Refusals := Proof.refusalsRare
theorem chair_counts : ChairCounts := Proof.chairCounts
theorem caps_met : CapsMet := Proof.capsMet
theorem slack_size : SlackSize := Proof.slackSize
end ExactSeeds.Robust
