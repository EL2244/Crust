import RobustTools.Proof.TalliesUse
import RobustTools.Proof.Commits
/-! The claim on tallies, with commit and reveal in place. -/
namespace RobustTools.Proof

theorem tallies : Tallies := tallies_of commits

end RobustTools.Proof
