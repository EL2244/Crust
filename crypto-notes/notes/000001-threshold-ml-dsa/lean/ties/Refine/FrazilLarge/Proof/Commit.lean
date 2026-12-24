import Refine.FrazilLarge.Proof.Commit.Add
import Refine.FrazilLarge.Proof.Commit.Send
/-! # The claims on Commit -/
namespace Refine.FrazilLarge

theorem noise_holds : Noise := Commit.noise
theorem commits_holds [X : frazil.Ext] : Commits := Commit.commits
theorem sums_holds [X : frazil.Ext] : Sums := Commit.sums

end Refine.FrazilLarge
