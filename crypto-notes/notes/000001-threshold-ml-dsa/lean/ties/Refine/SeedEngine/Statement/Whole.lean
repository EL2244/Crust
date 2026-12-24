import Refine.SeedEngine.Statement
import Refine.SeedEngine.Statement.Batch
import Refine.SeedEngine.Statement.Further
import Refine.SeedEngine.Statement.Guarding
import Refine.SeedEngine.Statement.Later
/-! # The five groups of claims -/
namespace Refine.SeedEngine

/-- All five, on the build that Statement.lean names. -/
def Whole : Prop := Claim ∧ Batch.Claim ∧ Further.Claim ∧ Later.Claim ∧ Batch.Guarding.Claim

end Refine.SeedEngine
