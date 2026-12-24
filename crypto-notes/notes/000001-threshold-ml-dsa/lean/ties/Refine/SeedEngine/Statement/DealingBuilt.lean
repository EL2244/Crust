import Refine.SeedEngine.Statement.LinkRun
/-! # The plans of the builder keep the rules on dealers -/
namespace Refine.SeedEngine.Batch.Build

/-- **Each plan that finish gives on a program of Built keeps the rules on dealers** that the claims on the link in a run need. -/
def BuiltDealing : Prop := ∀ c n, Built c n → ∀ P ∈ finish c, Dealing P

end Refine.SeedEngine.Batch.Build
