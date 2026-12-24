import Refine.SeedEngine.Statement.HonestRun
import Refine.SeedEngine.Statement.Build
/-! # The plans of the builder keep the rules on slots, panels and wires -/
namespace Refine.SeedEngine.Batch.Build

/-- **Each plan that finish gives on a program of Built is placed** as the claims on a whole batch need it. -/
def BuiltPlaced : Prop := ∀ c n, Built c n → ∀ P ∈ finish c, Placed P

end Refine.SeedEngine.Batch.Build
