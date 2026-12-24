import Refine.SeedEngineFirm.Witness.Last.Unnamed
/-! # The witnesses on a batch with a given wire and an own claim -/
namespace Refine.SeedEngineFirm.Proof
open Met
theorem passesMet : PassesMet := Last.passesMet
theorem endsMet : EndsMet := Last.endsMet
theorem unnamedMet : UnnamedMet := Last.unnamedMet
end Refine.SeedEngineFirm.Proof
