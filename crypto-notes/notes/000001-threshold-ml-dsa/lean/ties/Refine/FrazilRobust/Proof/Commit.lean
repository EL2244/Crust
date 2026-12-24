import Refine.FrazilRobust.Proof.Commit.Centres
import Refine.FrazilRobust.Proof.Commit.Add
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)
theorem sites_holds : Sites := Values.sites
theorem centres_holds : Centres := Values.centres
theorem commits_holds [Ext] : Commits := Values.commits
theorem adds_holds [Ext] : Adds := Values.adds
theorem commitJoined_holds : CommitJoined := Values.commit_joined
end Refine.FrazilRobust.Proof
