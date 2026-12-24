import Refine.SeedEngineFirm.Proof.Honest.Batch.Adds
/-! # The two parts of a point of a batch add up -/
namespace Refine.SeedEngineFirm.Proof
open Honest
theorem batchPartsAdd : BatchPartsAdd := Parts.partsAdd
theorem probedAdds : ProbedAdds := Parts.probedAdds
theorem batchKeeps : BatchKeeps := Parts.keeps
end Refine.SeedEngineFirm.Proof
