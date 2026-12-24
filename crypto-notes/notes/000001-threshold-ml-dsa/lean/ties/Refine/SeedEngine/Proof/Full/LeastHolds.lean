import Refine.SeedEngine.Statement.RunCalls
import Refine.SeedEngine.Proof.Full.Least
/-! # The claim on the counts of a check -/
namespace Refine.SeedEngine.Batch.Full

theorem least_holds : Least := fun n l _ => least_facts n l

end Refine.SeedEngine.Batch.Full
