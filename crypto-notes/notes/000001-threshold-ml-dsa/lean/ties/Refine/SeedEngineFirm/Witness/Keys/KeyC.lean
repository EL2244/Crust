import Refine.SeedEngineFirm.Witness.Keys.Check
/-! # Two runs of the check in the kernel -/
namespace Refine.SeedEngineFirm.Met.Keys
open Fips204
set_option maxRecDepth 100000

theorem keyC : Checked 2 234 (integerToBytes 4 32) (integerToBytes 8 32) :=
  check_spec (by decide +kernel) (by decide +kernel)

end Refine.SeedEngineFirm.Met.Keys
