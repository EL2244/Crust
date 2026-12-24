import Consensus.Statement.Layers
namespace Consensus
open Common

theorem layered_of_safety (h : Safety) : Layered := fun G n _ _ _ _ _ _ a => h G n _ a
theorem paired_of_safety (h : Safety) : Paired := fun _ _ _ _ G n _ _ a => layered_of_safety h G n _ _ _ _ _ _ a

end Consensus
