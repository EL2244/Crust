import Refine.SeedEngine.Base
import Refine.SeedEngine.Batch
import Refine.SeedEngine.Further
import Refine.SeedEngine.Guarding
import Refine.SeedEngine.Later
import Refine.SeedEngine.Statement.Whole
/-! # The claims on seed-engine and clmul -/
namespace Refine.SeedEngine.Main
theorem base : Claim := SeedEngine.refines
theorem batch : Batch.Claim := Batch.refines
theorem further : Further.Claim := Further.refines
theorem later : Later.Claim := Later.refines
theorem guarding : Batch.Guarding.Claim := Batch.Guarding.refines
theorem refines : Whole := ⟨base, batch, further, later, guarding⟩
end Refine.SeedEngine.Main
