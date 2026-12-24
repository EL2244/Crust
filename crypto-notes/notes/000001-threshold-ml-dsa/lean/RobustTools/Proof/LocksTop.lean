import RobustTools.Proof.LocksReady
import RobustTools.Proof.Tallies
import RobustTools.Proof.Commits
/-! Who is ready, with no premise left. -/
namespace RobustTools.Proof

theorem ready : Ready := ready_of (tallies_of commits)

end RobustTools.Proof
